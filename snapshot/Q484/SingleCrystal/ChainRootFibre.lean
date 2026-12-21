import Q484.SingleCrystal.ChainDoubleInitial
import Q484.Height.SchemeFibre
namespace Q484.JointCrystal
open Q484.Height Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem chainRootSection {A L H T : Type} [AddCommGroup A] [Field L]
    [AddCommGroup H] [AddCommGroup T] (D : SigmaExtension A L) (q : A)
    (p : T →+ H) (κ : p.ker ≃+ Additive Lˣ) (s : H → T) (hs : ∀ a, p (s a) = a)
    (φ : H →+ A)
    (hμ : ∀ a b, κ ⟨s a + s b - s (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)
    (a : H) (b : D.Point q) (h : b.base = φ a) :
    ∃! y, p y = a ∧ D.sectionLift q p κ s hs φ hμ y = b := by
  let k := κ.symm b.value
  have hk : p k.val = 0 := k.property
  have he : p (k.val + s a) = a := by rw [map_add,hk,hs,zero_add]
  refine ⟨k.val + s a,⟨he,?_⟩,?_⟩
  · apply SigmaExtension.Point.ext
    · exact (congrArg φ he).trans h.symm
    · rw [SigmaExtension.sectionLift_value]
      refine (congrArg κ ?_).trans (κ.apply_symm_apply b.value)
      apply Subtype.ext
      change k.val + s a - s (p (k.val + s a)) = k.val
      rw [he,add_sub_cancel_right]
  · rintro y ⟨hy,e⟩
    have ey := congrArg SigmaExtension.Point.value e
    rw [SigmaExtension.sectionLift_value] at ey
    have ek := congrArg Subtype.val (κ.injective (ey.trans (κ.apply_symm_apply b.value).symm))
    change y - s (p y) = k.val at ek
    rw [hy] at ek
    exact sub_eq_iff_eq_add.mp ek

variable {K L I A : Type} [Field K] [Field L] [Algebra K L] [LinearOrder I] [Fintype I]
  [AddCommGroup A] {B G : Over (Spec (.of K))} {S : PairIndex I → Over (Spec (.of K))}
  [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
  [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
local notation "X" => Over.mk (fieldSpecMap K L)
local notation "pair(" i "," j ")" => (Subtype.mk (i,Subtype.val j) (Subtype.property j) : PairIndex I)

theorem chainRootFibre (N : ℕ) (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, IsMonHom (f j)] [∀ i, IsMonHom (u ≫ Pi.π (fun _ : I => B) i)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (D : SigmaExtension A L) (φ : schemePoints B X →+ A)
    (mark : ∀ i : I, upperMarks i → schemePoints B X)
    (κ : ∀ (i : I) (j : upperMarks i), (mapFieldPoints (L:=L) (f (pair(i,j)))).ker ≃+ Additive Lˣ)
    (s : ∀ (i : I) (j : upperMarks i), schemePoints B X → schemePoints (S (pair(i,j))) X)
    (hs : ∀ (i : I) (j : upperMarks i) a, mapFieldPoints (f (pair(i,j))) (s i j a) = a)
    (cocycle : ∀ i j a b, κ i j ⟨s i j a + s i j b - s i j (a+b), by
      change mapFieldPoints (f (pair(i,j))) _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i j))) :
    let π := fun i => mapFieldPoints (L:=L) (u ≫ Pi.π (fun _ : I => B) i)
    let lift := fun (i : I) (j : upperMarks i) =>
      (D.sectionLift (φ (mark i j)) _ (κ i j) (s i j) (hs i j) φ (cocycle i j)).comp
        (mapFieldPoints (v ≫ Pi.π S (pair(i,j))))
    (∀ i j x, D.model.π (φ (mark i j)) (lift i j x) = φ (π i x)) ∧
    (∀ x, (∀ i, π i x = 0) → (∀ i j, lift i j x = 0) →
      ∃! y, (∀ i, π i y = 0) ∧ (∀ i j, lift i j y = 0) ∧ N • y = x) ∧
    (∀ (a : I → schemePoints B X) (b : ∀ i j, D.Point (φ (mark i j))),
      (∀ i j, D.model.π (φ (mark i j)) (b i j) = φ (a i)) →
      ∃ x, (∀ i, π i x = a i) ∧ ∀ i j, lift i j x = b i j) := by
  intro π lift
  let e := schemeFibreEquiv (L:=L) f u v sq
  have zero (x : schemePoints G X) (hx : ∀ i, π i x = 0) (hy : ∀ i j, lift i j x = 0) : x = 0 := by
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    refine Prod.ext (funext hx) ?_
    funext k
    rcases k with ⟨⟨i,l⟩,hil⟩
    let j : upperMarks i := ⟨l,hil⟩
    have step := chainRootSection D (φ (mark i j)) _ (κ i j) (s i j) (hs i j) φ (cocycle i j)
      0 0 (map_zero φ).symm
    exact step.unique ⟨((e x).property (pair(i,j))).trans (hx i),hy i j⟩ ⟨map_zero _,map_zero _⟩
  refine ⟨fun i j x => congrArg φ ((e x).property (pair(i,j))),?_,?_⟩
  · intro x hx hy
    refine ⟨0,⟨fun i => map_zero _,fun i j => map_zero _,(smul_zero N).trans (zero x hx hy).symm⟩,?_⟩
    exact fun y h => zero y h.1 h.2.1
  · intro a b hb
    choose c hc using fun i j => (chainRootSection D (φ (mark i j)) _ (κ i j) (s i j)
      (hs i j) φ (cocycle i j) (a i) (b i j) (hb i j)).exists
    let y : fibreGroup (fun j => mapFieldPoints (L:=L) (f j)) :=
      ⟨(a,fun k => c k.val.1 ⟨k.val.2,k.property⟩),fun k => (hc k.val.1 ⟨k.val.2,k.property⟩).1⟩
    refine ⟨e.symm y,fun i => congrArg (fun z => z.val.1 i) (e.apply_symm_apply y),?_⟩
    intro i j
    exact (congrArg (fun z => D.sectionLift (φ (mark i j)) _ (κ i j) (s i j)
      (hs i j) φ (cocycle i j) (z.val.2 (pair(i,j)))) (e.apply_symm_apply y)).trans (hc i j).2
#print axioms chainRootSection
#print axioms chainRootFibre
end
end Q484.JointCrystal
