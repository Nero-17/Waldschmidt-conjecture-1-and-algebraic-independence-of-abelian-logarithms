import Q484.SingleCrystal.ChainDoubleKeep
import Q484.JointCrystal.ManyNodeFrameDouble
import Q484.HeightComplex.BadAxes
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem chainDoubleRows [Fintype I]
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)

    (h₀ : ∀ x, x ≠ 0 → φ₀ x ≠ 0) (h₁ : ∀ x, x ≠ 0 → φ₁ x ≠ 0)
    (inj : Function.Injective φ₁) (neg : ∀ x, φ₁ (-x) = -φ₁ x)
    (hm : ∀ i j, mark i j ≠ 0)
    (hz₀ : φ₀ 0 = 0) (hz₁ : φ₁ 0 = 0)
    (charts : Idx → EllipticChart Lab) (A : FrameForms Lab d)
    {f : Idx → ℂ → ℂ} (disc : ∀ i, SlopeDisc (charts i).S (f i) (charts i).X (charts i).Y (charts i).ζ ⊤)
    (u : ∀ i, ℂ →+ Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ))
    (aff : ∀ i t, (charts i).S t ≠ 0 → ∃ he, u i t = Point.some ((charts i).X t) ((charts i).Y t/2) he)
    (zeroes : ∀ i z, (charts i).S z = 0 ↔ u i z = 0)
    (hp : ∀ i j, u i ((charts i).q i j) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F (doubleGridP W₀ W₁ mark φ₁ i j))
    (hs : ∀ i j, (charts i).s i j = -2 * (charts i).X ((charts i).q i j) / (charts i).Y ((charts i).q i j))
    (periods : Idx → FW.Periods)
    (zeros : ∀ i z, (charts i).S z = 0 → ∃ k, z = FW.period (periods i) k) :
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx (manyNodeDoubleGood base mark)
    let val := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let grid := fun x j => (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ)
    (∀ x : G,
      let y := curveModelDecode N P₀ Q hQ basis β₀ β (x ∘ idx.symm)
      let r := x (idx.symm .scalar)
      let z := curveModelMarked N P₀ y.1
      let a := fun j => (y.2.1 j).val
      let b := fun j => (y.2.2 j).val
      let p := grid x
      (∀ i, u i (A.z i p) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i)) ∧
      (keep x → A.x p = (r.val:ℂ)/N ∧
       (∀ i, algebraMap F ℂ (vec r z a b i) = A.t i p - (charts i).ζ (A.z i p)) ∧
       ∀ i j, algebraMap F ℂ (tor r z a b i j) * sigmaInverse (charts i).S (A.z i p) ((charts i).q i j) =
        Complex.exp (A.γ i j p - A.t i p * (charts i).q i j))) →
    (∀ x, keep x → GridManyValues (algebraMap F ℂ) (val x) A charts (grid x)) ∧
    (∀ y : Multiplicative G, (∀ i, ∀ t ∈ hpPoleMarks (charts i) i, ∀ k,
      A.z i (hpComplexCenter y) - t ≠ FW.period (periods i) k) → keep y.toAdd) := by
  intro keep val grid links
  constructor
  · intro x hx
    obtain ⟨hpoint,good⟩ := links x
    obtain ⟨hscl,hv,hc⟩ := good hx
    exact manyNodeDoublePhysical_values W₀ W₁ base mark φ₀ φ₁ vec tor _ _ _ _ h₀ h₁ inj neg hm hx
      charts A (grid x) disc u aff zeroes hscl hpoint hp hv hs hc
  · intro y away
    exact chainDoubleKeep W₀ W₁ base mark φ₀ φ₁ (y.toAdd (idx.symm .scalar)) _ _ _ hz₀ hz₁ neg charts A (grid y.toAdd)
      u zeroes (links y.toAdd).1 hp periods zeros away
#print axioms chainDoubleRows
end
end Q484.JointCrystal
