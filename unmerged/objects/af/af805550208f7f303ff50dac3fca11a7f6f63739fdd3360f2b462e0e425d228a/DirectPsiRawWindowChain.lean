import Q484.SignedFull.DirectPsiOrbitDenWindow
import Q484.SignedFull.DirectPsiRawWindowVector
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Geometry Q484.JointCrystal.ManyNodeVectorModel CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {I E F K : Type} [LinearOrder I] [AddCommGroup E]
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    {N d : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (M₀ M₁ : ManyNodeVectorModel K)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (φ₀ : M₀.A.pointsOver F → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (φ₁ : M₁.A.pointsOver F → WeierstrassCurve.Affine.Point (W₁.baseChange F))

open Q484.Smooth NumberField Finset
open scoped Classical NumberField
variable [Fintype I]
theorem rawWindowVectorChain (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (e : Fin d ≃ Col I (PairIndex I)) (pv : E →+ (I → M₁.E.ambientPoints F))
    (root : ZMod N → F) (base : E → I → M₁.A.pointsOver F)
    (marks : I → M₁.A.points)
    (mark : ∀ i : I, upperMarks i → M₁.A.pointsOver F)
    (markEq : ∀ i j, mark i j = restrictPoints M₁.A.variety (fieldPointArrow K F) (marks j.val))
    (tor : ZMod N → E → (Fin 2 → M₀.A.pointsOver F) → (Fin 2 → M₁.A.pointsOver F) →
      ∀ i, Labels (upperMarks (I:=I)) i → F)
    (recv : Finset (FinitePlace F)) (acceptedBad : FinitePlace F → Finset (Fin d → ZMod N))
    (q count : ℕ) (x C : ℝ) :
    let c := fun i => (gridAffineX W₁ (φ₁ (restrictPoints M₁.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M₀ M₁ β₀ β₁ pv
    let gen := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e
      (rawWindowBasis M₀ M₁ β₀ β₁) (rawWindowCoord M₀ M₁ β₀ β₁ W₀ W₁ φ₀ φ₁)
      root (Multiplicative.ofAdd y)
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoubleGood base mark)
    let vals := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let u := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowMoving W₁ base φ₁ vec)
    let τ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowTorus W₁ mark φ₁ tor)
    let raw := fun y => rawPsiPoint (gen y) c (fun j => j.val.1) (fun j => j.val.2) (u y) (τ y)
    ChainNodeBounds e.symm q count x C recv (fun y => ratio (point (ok y) (vals y))) →
    let pt := fun y => if ok y then raw y else 0
    let budget := C * (1 + Real.log N + ((⌈x^31⌉₊^2 : ℕ).choose 2 : ℝ))
    ∃ (locus : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
      (bad : FinitePlace F → Finset (Fin d → ZMod N)) (D : (Fin d → ZMod N) → Ideal (𝓞 F)) (L : Ideal (𝓞 F)),
      (∀ v ∉ recv, ∀ r, ∑ b, (locus v b r).card ≤ count) ∧
      (∀ v ∈ recv, bad v = acceptedBad v) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v ↔ curveBoxChartKeep e (locus v) y) ∧
      (∀ y, D y ≠ ⊥) ∧ L ≠ ⊥ ∧ (∀ y j, IdealClears (D y) (pt y j)) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → emultiplicity v.maximalIdeal.asIdeal (D y) ≤
        emultiplicity v.maximalIdeal.asIdeal L) ∧
      (∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) budget) ∧
      (∀ y, normalizedLogNorm (D y) ≤ budget) ∧ normalizedLogNorm L ≤ budget + Real.log N := by
  intro c vec gen
  obtain ⟨hx,h₁,h₀⟩ := rawWindowVectorMatch M₀ M₁ β₀ β₁ W₀ W₁ φ₀ φ₁ P₀ Q hQ basis e pv root
  refine rawWindowChainIdeals W₀ W₁ base mark φ₀ φ₁ vec tor P₀ Q hQ basis β₀ β₁ e c
    ?_ gen hx h₁ h₀ recv acceptedBad q count x C
  intro i j
  rw [markEq]
  exact (inv_inv _).symm

#print axioms rawWindowVectorChain
end
end Q484.Signed.Direct
