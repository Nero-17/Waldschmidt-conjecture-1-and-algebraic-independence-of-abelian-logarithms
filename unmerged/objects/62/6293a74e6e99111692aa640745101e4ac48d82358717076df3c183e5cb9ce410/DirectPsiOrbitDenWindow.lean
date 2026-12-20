import Q484.SignedFull.DirectPsiOrbitDenChain
import Q484.SignedFull.DirectPsiRawWindowHeight
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Idx" => I ⊕ (Bool × Fin 2)
variable (W₀ W₁ : WeierstrassCurve.Affine K)
variable (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
variable (φ₀ : A₀ → WeierstrassCurve.Affine.Point (W₀.baseChange F))
variable (φ₁ : A₁ → WeierstrassCurve.Affine.Point (W₁.baseChange F))
variable (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
variable (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels (upperMarks (I:=I)) i → F)


open Q484.Smooth NumberField Finset
open scoped Classical NumberField
variable [Fintype I] {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "Grid" => (Fin d → ZMod N)
theorem rawWindowChainIdeals
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (e : Fin d ≃ Col I (PairIndex I))
    (c : I → F) (hc : ∀ i : I, ∀ (j : upperMarks i), gridAffineX W₁ (φ₁ (mark i j)) = (c j.val)⁻¹)
    (gen : Grid → ChosenGenerator I (PairIndex I) → F)
    (hx : ∀ y, gen y (.inl ()) = ((y (e.symm .scalar)).val:F)/N)
    (h₁ : ∀ y l t, gen y (.inr (.inl (.inr (.inl l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (true,l)),gridAffineX W₁ (φ₁ (b l)),gridAffineY W₁ (φ₁ (b l))] t) y)
    (h₀ : ∀ y l t, gen y (.inr (.inl (.inr (.inr l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (false,l)),gridAffineX W₀ (φ₀ (a l)),gridAffineY W₀ (φ₀ (a l))] t) y)
    (recv : Finset (FinitePlace F)) (acceptedBad : FinitePlace F → Finset Grid)
    (q count : ℕ) (x C : ℝ) :
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoubleGood base mark)
    let vals := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let u := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowMoving W₁ base φ₁ vec)
    let τ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowTorus W₁ mark φ₁ tor)
    let raw := fun y => rawPsiPoint (gen y) c (fun j => j.val.1) (fun j => j.val.2) (u y) (τ y)
    ChainNodeBounds e.symm q count x C recv (fun y => ratio (point (ok y) (vals y))) →
    let pt := fun y => if ok y then raw y else 0
    let budget := C * (1 + Real.log N + ((⌈x^31⌉₊^2 : ℕ).choose 2 : ℝ))
    ∃ (locus : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
      (bad : FinitePlace F → Finset Grid) (D : Grid → Ideal (𝓞 F)) (L : Ideal (𝓞 F)),
      (∀ v ∉ recv, ∀ r, ∑ b, (locus v b r).card ≤ count) ∧
      (∀ v ∈ recv, bad v = acceptedBad v) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v ↔ curveBoxChartKeep e (locus v) y) ∧
      (∀ y, D y ≠ ⊥) ∧ L ≠ ⊥ ∧ (∀ y j, IdealClears (D y) (pt y j)) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → emultiplicity v.maximalIdeal.asIdeal (D y) ≤
        emultiplicity v.maximalIdeal.asIdeal L) ∧
      (∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) budget) ∧
      (∀ y, normalizedLogNorm (D y) ≤ budget) ∧ normalizedLogNorm L ≤ budget + Real.log N := by
  intro ok vals u τ raw bounds
  refine psiOrbitChainIdeals e ok vals raw ?_ recv acceptedBad q count x C bounds
  intro y hy j
  let args := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (fun r z a b => (r,z,a,b)) y
  exact rawWindowRatio W₀ W₁ base mark φ₀ φ₁ vec tor c hc args.1 args.2.1 args.2.2.1 args.2.2.2
    (gen y) (hx y) (h₁ y) (h₀ y) hy j
#print axioms rawWindowChainIdeals
end
end Q484.Signed.Direct
