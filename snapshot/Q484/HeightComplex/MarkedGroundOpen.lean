import Q484.HeightComplex.MarkedSectionAll
import Q484.HeightFull.MarkedUnitOrbitNatural
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry IntegralTorus
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {L F : Type} [Field L] [Field F] [Algebra L F]
    {B : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "U" => Over.mk (fieldSpecMap L F)
local notation "ι" => restrictPoints B (fieldPointArrow L F)


open Q484.HeightFull

private theorem extendGood {A D : Type*} [AddCommGroup A] [AddCommGroup D] [Infinite A]
    (π : D →+ A) (bad : Set A) (hf : bad.Finite) (Q : A → D → Prop)
    (good : ∀ b, b ∉ bad → ∃ x, π x = b ∧ Q b x) :
    ∃ s : A → D, (∀ b, π (s b) = b) ∧ ∀ b, b ∉ bad → Q b (s b) := by
  have hall : ∀ b, ∃ x, π x = b ∧ (b ∉ bad → Q b x) := by
    intro b
    by_cases hb : b ∈ bad
    · have inj : Function.Injective (fun a : A => b - a) := by
        intro a c e
        exact sub_right_inj.mp e
      obtain ⟨a,ha⟩ := (hf.union (hf.preimage inj.injOn)).exists_notMem
      obtain ⟨x,hx,_⟩ := good a (fun h => ha (Or.inl h))
      obtain ⟨y,hy,_⟩ := good (b-a) (fun h => ha (Or.inr h))
      exact ⟨x+y,by rw [map_add,hx,hy,add_sub_cancel],fun h => (h hb).elim⟩
    · obtain ⟨x,hx,h⟩ := good b hb
      exact ⟨x,hx,fun _ => h⟩
  choose s hs h using hall
  exact ⟨s,hs,h⟩

theorem markedGroundOpen [Infinite (schemePoints B O)] {I : Type} {J : I → Type}
    {T : ∀ i, J i → Over (Spec (.of L))} [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (P : ∀ i, J i → schemePoints B O)
    (S : ∀ i j, schemePoints B U → schemePoints (T i j) U)
    (Op : ∀ i, J i → Over (Spec (.of L))) (incl : ∀ i j, Op i j ⟶ B) [∀ i j, IsOpenImmersion (incl i j).left]
    (secT : ∀ i j, Op i j ⟶ T i j)
    (chartT : ∀ i j b, b ≠ 0 → b ≠ ι (P i j) → b ≠ -ι (P i j) →
       ∃ u : U ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (S i j b).toMul)
    (toBase : ∀ i j, T i j ⟶ B) [∀ i j, IsMonHom (toBase i j)]
    (hsec : ∀ i j, secT i j ≫ toBase i j = incl i j) :
    ∃ s₀ : ∀ i j, schemePoints B O → schemePoints (T i j) O,
      (∀ i j b, markedGroundMap (toBase i j) (s₀ i j b) = b) ∧
      ∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j →
        ∃ u : O ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (s₀ i j b).toMul := by
  have hall : ∀ i j, ∃ s : schemePoints B O → schemePoints (T i j) O,
      (∀ b, markedGroundMap (toBase i j) (s b) = b) ∧
      ∀ b, b ∉ ({0,P i j,-P i j} : Set (schemePoints B O)) →
        ∃ u : O ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (s b).toMul := by
    intro i j
    refine extendGood (markedGroundMap (toBase i j)) {0,P i j,-P i j}
      (((Set.finite_singleton _).insert _).insert _)
      (fun b x => ∃ u : O ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = x.toMul) ?_
    intro b hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hb
    have inj := fieldPoints_injective L F B
    obtain ⟨v,hv,_⟩ := chartT i j (ι b) ((map_ne_zero_iff _ inj).mpr hb.1)
      (inj.ne hb.2.1) (by rw [← map_neg]; exact inj.ne hb.2.2)
    have hr : Set.range b.toMul.left ⊆ Set.range (incl i j).left := by
      rintro _ ⟨y,rfl⟩
      refine ⟨v.left (⊥ : PrimeSpectrum F),?_⟩
      have eq := congrArg (fun a : U ⟶ B => a.left (⊥ : PrimeSpectrum F)) hv
      change (incl i j).left (v.left (⊥ : PrimeSpectrum F)) =
        b.toMul.left ((fieldPointArrow L F).left (⊥ : PrimeSpectrum F)) at eq
      exact eq.trans (congrArg b.toMul.left (Subsingleton.elim (α := PrimeSpectrum L) _ _))
    let w := IsOpenImmersion.lift (incl i j).left b.toMul.left hr
    have hw : w ≫ (incl i j).left = b.toMul.left := IsOpenImmersion.lift_fac _ _ _
    let u : O ⟶ Op i j := Over.homMk w (by
      rw [← Over.w (incl i j),← Category.assoc,hw,Over.w b.toMul])
    have hu : u ≫ incl i j = b.toMul := Over.OverMorphism.ext hw
    refine ⟨Additive.ofMul (u ≫ secT i j),?_,u,hu,rfl⟩
    apply Additive.toMul.injective
    change (u ≫ secT i j) ≫ toBase i j = b.toMul
    rw [Category.assoc,hsec,hu]
  choose s hs h using hall
  refine ⟨s,hs,?_⟩
  intro i j b h0 h1 h2
  exact h i j b (by simp [h0,h1,h2])

#print axioms markedGroundOpen
end Q484.Height
