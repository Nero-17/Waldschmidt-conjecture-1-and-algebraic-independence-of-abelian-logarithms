import Q484.SingleCrystal.ChainVectorDouble
import Q484.SingleCrystal.ChainVectorAwayPhysical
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
open Real Q484.Height.MarkedUnit
set_option maxRecDepth 12000

theorem away_double {I : Type} [Fintype I] [LinearOrder I] (M₀ M₁ : ManyNodeVectorModel K)
    (R : I → M₁.E.points) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
    (M N : ℕ) [NeZero N], 0 < M → ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ u, coefficientCost u b (fun _ => 0) ≤ B*(1+log (M*N : ℕ))) ∧
    ∀ {Z : Type} [AddCommGroup Z] {J : I → Type} {d : ℕ}
    (P Q : Z) (hQ : N • Q = P)
    (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I)) (p : Z →+ (I → M₁.E.ambientPoints F))
    (hR : ∀ i, p P i = restrictPoints M₁.E.total (fieldPointArrow K F) (R i))
    (base : Z →+ (I → M₁.A.pointsOver F))
    (proj : ∀ z i, M₁.E.project _ (p z i) = base z i)
    (W₀ W₁ : WeierstrassCurve.Affine K) (mark : ∀ i, J i → M₁.A.pointsOver F)
    (aux : ∀ i, J i → Fin 3 → M₁.A.pointsOver F)
    (φ₀ : M₀.A.pointsOver F →+ Point (W₀.baseChange F)) (inj₀ : Function.Injective φ₀)
    (φ₁ : M₁.A.pointsOver F →+ Point (W₁.baseChange F)) (inj₁ : Function.Injective φ₁)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (recv : Finset (FinitePlace F)),
    let X := fun a => markedX (φ₁ a)
    let X₀ := fun a => markedX (φ₀ a)
    let vec := vector M₀ M₁ β₀ β₁ p
    let R := fun v : FinitePlace F => exp (2*log ((v ((M*N:ℕ):F))⁻¹))
    (∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let r := y (idx.symm .scalar)
      let dec := curveModelDecode N P Q hQ basis β₀ β₁ (y ∘ idx.symm)
      let z := curveModelMarked N P dec.1
      let a := fun j => (dec.2.1 j).val
      let t := fun j => (dec.2.2 j).val
      N • z = r.val • P → (∀ j, N • a j = 0) → (∀ j, N • t j = 0) →
      (∀ i, base z i ≠ 0 ∧ v (X (base z i)) ≤ R v) →
      (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j), base z i + w ≠ 0 ∧ v (X (base z i + w)) ≤ R v) →
      (∀ j, t j ≠ 0 ∧ v (X (t j)) ≤ R v) → (∀ j, a j ≠ 0 ∧ v (X₀ (a j)) ≤ R v) →


      ∀ i, v (vec r z a t i) ≤ exp (b v)) := by
  let Y := row (I:=I) M₀ M₁
  letI : ∀ i, IsClosedImmersion (Y i).e := fun i => (Y i).closed
  obtain ⟨B,hB,run⟩ := manyNodeVectorAwayPhysical (A:=fun i => (Y i).A)
    (fun i => (Y i).E) (fun i => (Y i).e) (fun i => (Y i).he)
    (fun i => (Y i).s) (fun i => (Y i).hs) (fun i => (Y i).k)
    (ground M₀ M₁ R) (fun i => (Y i).c) (fun i => (Y i).coeff) (fun i => (Y i).model)
  refine ⟨B,hB,?_⟩
  intro F _ _ _ M N _ hm
  obtain ⟨b,hb,cb,bound⟩ := run F M N hm
  refine ⟨b,hb,cb,?_⟩
  intro Z _ J d P Q hQ basis β₀ β₁ idx p hR base proj W₀ W₁ mark aux φ₀ inj₀ φ₁ inj₁ compat₀ compat₁ recv X X₀ vec
  apply bound idx P Q hQ basis β₀ β₁ base mark aux X₀ X vec recv
  intro y r dec z a t hx ht ha i
  have eq (W : WeierstrassCurve.Affine K) : markedX (E := W.baseChange F) = gridAffineX W := by
    funext u
    cases u <;> rfl
  unfold X X₀
  rw [eq,eq]
  rcases i with i | ⟨_ | _,j⟩
  · exact M₁.reads_value W₁ φ₁ inj₁ compat₁ (R i) r (p z i) _ (proj z i) (hx i)
      (manyNodeVectorMarked M₁.E R P Q hQ basis β₀ β₁ idx p hR y i)
  · exact M₀.reads_pure W₀ φ₀ inj₀ compat₀ r β₀ (dec.2.1 j) (ha j)
  · exact M₁.reads_pure W₁ φ₁ inj₁ compat₁ r β₁ (dec.2.2 j) (ht j)
#print axioms away_double
end ManyNodeVectorModel
end
end Q484.JointCrystal
