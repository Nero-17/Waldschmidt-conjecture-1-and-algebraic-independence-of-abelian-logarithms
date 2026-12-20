import Q484.Height.SchemeFibre
import Q484.HeightComplex.FactorModeColumns
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open ComplexFactor
variable {K L I : Type} [Field K] [Field L] [Algebra K L] [LinearOrder I] [Fintype I]
  {B G : Over (Spec (.of K))} {H : PairIndex I → Over (Spec (.of K))}
  (π : ∀ j, H j ⟶ B)
  (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
  (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow π))
  [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (π j)]
  [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
  {V D : Over (Spec (.of K))} [GrpObj V] [IsCommMonObj V] [GrpObj D] [IsCommMonObj D]
  (p : V ⟶ B) [IsMonHom p] (r : D ⟶ G) (s : D ⟶ ∏ᶜ fun _ : I => V)
  (joint : IsPullback r s u (Pi.lift fun i => Pi.π (fun _ : I => V) i ≫ p))
  [IsMonHom r] [∀ i, IsMonHom (s ≫ Pi.π (fun _ : I => V) i)]
local notation "X" => Over.mk (fieldSpecMap K L)
set_option quotPrecheck false
local notation "idx" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
set_option maxHeartbeats 1800000
include sq joint

theorem schemeJointSurj
    (a : I → schemePoints B X)
    (b : ∀ i j, schemePoints (H (idx i j)) X) (c : I → schemePoints V X)
    (hb : ∀ i j, mapFieldPoints (π (idx i j)) (b i j) = a i)
    (hc : ∀ i, mapFieldPoints p (c i) = a i) :
    ∃ x : schemePoints D X,
      (∀ i, mapFieldPoints (r ≫ u ≫ Pi.π (fun _ : I => B) i) x = a i) ∧
      (∀ i j, mapFieldPoints (r ≫ v ≫ Pi.π H (idx i j)) x = b i j) ∧
      ∀ i, mapFieldPoints (s ≫ Pi.π (fun _ : I => V) i) x = c i := by
  obtain ⟨y,hy⟩ := (schemeFibreEquiv (L:=L) π u v sq).surjective
    ⟨(a,fun j => b j.val.1 ⟨j.val.2,j.property⟩),fun j => hb _ _⟩
  have ha (i : I) : y.toMul ≫ u ≫ Pi.π (fun _ : I => B) i = (a i).toMul :=
    congrArg (fun t => (t.val.1 i).toMul) hy
  let d := Pi.lift (fun i => (c i).toMul)
  have hw : y.toMul ≫ u = d ≫ Pi.lift (fun i => Pi.π (fun _ : I => V) i ≫ p) := by
    apply Pi.hom_ext
    intro i
    simp only [d,Category.assoc,Pi.lift_comp_π,Pi.lift_comp_π_assoc,ha]
    exact congrArg Additive.toMul (hc i).symm
  refine ⟨Additive.ofMul (joint.lift y.toMul d hw),?_,?_,?_⟩
  · intro i
    apply Additive.toMul.injective
    change joint.lift y.toMul d hw ≫ r ≫ u ≫ Pi.π _ i = _
    rw [← Category.assoc,joint.lift_fst,ha]
  · intro i j
    apply Additive.toMul.injective
    change joint.lift y.toMul d hw ≫ r ≫ v ≫ Pi.π _ (idx i j) = _
    rw [← Category.assoc,joint.lift_fst]
    exact congrArg (fun t => (t.val.2 (idx i j)).toMul) hy
  · intro i
    apply Additive.toMul.injective
    change joint.lift y.toMul d hw ≫ s ≫ Pi.π _ i = _
    rw [← Category.assoc,joint.lift_snd]
    exact Pi.lift_comp_π _ _

theorem schemeJointVsur (hp : Function.Surjective (mapFieldPoints (L:=L) p))
    (a : I → schemePoints B X)
    (b : ∀ i j, schemePoints (H (idx i j)) X)
    (hb : ∀ i j, mapFieldPoints (π (idx i j)) (b i j) = a i) :
    ∃ x : schemePoints D X,
      (∀ i, mapFieldPoints (r ≫ u ≫ Pi.π (fun _ : I => B) i) x = a i) ∧
      ∀ i j, mapFieldPoints (r ≫ v ≫ Pi.π H (idx i j)) x = b i j := by
  choose c hc using fun i => hp (a i)
  obtain ⟨x,ha,hb',_⟩ := schemeJointSurj π u v sq p r s joint a b c hb hc
  exact ⟨x,ha,hb'⟩
#print axioms schemeJointVsur
end Q484.Height


