import Q484.SingleCrystal.ChainVectorModel
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal WeierstrassCurve.Affine
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace ManyNodeVectorModel
variable {I F Z : Type} [Fintype I] [LinearOrder I] [Field F] [NumberField F] [Algebra K F]
    [AddCommGroup Z] {N d : ℕ} [NeZero N] (M₀ M₁ : ManyNodeVectorModel K)
    (R : I → M₁.E.points) (P Q : Z) (hQ : N • Q = P)
    (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I)) (p : Z →+ (I → M₁.E.ambientPoints F))
    (hR : ∀ i, p P i = restrictPoints M₁.E.total (fieldPointArrow K F) (R i))
local notation "Idx" => I ⊕ (Bool × Fin 2)

def row : Idx → ManyNodeVectorModel K
  | .inl _ => M₁
  | .inr (false,_) => M₀
  | .inr (true,_) => M₁

def ground : ∀ i : Idx, (row M₀ M₁ i).E.points
  | .inl i => R i
  | .inr (false,_) => (0 : M₀.E.points)
  | .inr (true,_) => (0 : M₁.E.points)

def vector (_ : ZMod N) (z : Z) (a : Fin 2 → M₀.A.pointsOver F) (b : Fin 2 → M₁.A.pointsOver F) : Idx → F
  | .inl i => M₁.value (p z i)
  | .inr (false,j) => M₀.value (M₀.pure β₀ (a j))
  | .inr (true,j) => M₁.value (M₁.pure β₁ (b j))

include hR in
theorem reads_double [DecidableEq F] {J : I → Type}
    (W₀ W₁ : WeierstrassCurve.Affine K) (mark : ∀ i, J i → M₁.A.pointsOver F)
    (φ₀ : M₀.A.pointsOver F →+ Point (W₀.baseChange F)) (inj₀ : Function.Injective φ₀)
    (φ₁ : M₁.A.pointsOver F →+ Point (W₁.baseChange F)) (inj₁ : Function.Injective φ₁)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (tor : ZMod N → Z → (Fin 2 → M₀.A.pointsOver F) → (Fin 2 → M₁.A.pointsOver F) → ∀ i, Labels J i → F) :
    let base := fun z i => M₁.E.project _ (p z i)
    let ok := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx (manyNodeDoubleGood base mark)
    let a := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ (vector M₀ M₁ β₀ β₁ p) tor)
    ∀ x, ok x → ∀ i, (row M₀ M₁ i).reads (ground M₀ M₁ R i) (x (idx.symm .scalar))
      ((a x).W i) ((a x).B i) := by
  intro base ok a x hx i
  let y := curveModelDecode N P Q hQ basis β₀ β₁ (x ∘ idx.symm)
  let r := x (idx.symm .scalar)
  let z := curveModelMarked N P y.1
  change Good (base z) mark ∧ (∀ j, (y.2.1 j).val ≠ 0) ∧ (∀ j, (y.2.2 j).val ≠ 0) at hx
  rcases i with i | ⟨_ | _,j⟩
  · exact M₁.reads_value W₁ φ₁ inj₁ compat₁ (R i) r (p z i) _ rfl (hx.1 i).1
      (manyNodeVectorMarked M₁.E R P Q hQ basis β₀ β₁ idx p hR x i)
  · exact M₀.reads_pure W₀ φ₀ inj₀ compat₀ r β₀ (y.2.1 j) (hx.2.1 j)
  · exact M₁.reads_pure W₁ φ₁ inj₁ compat₁ r β₁ (y.2.2 j) (hx.2.2 j)

#print axioms reads_double
end ManyNodeVectorModel
end
end Q484.JointCrystal
