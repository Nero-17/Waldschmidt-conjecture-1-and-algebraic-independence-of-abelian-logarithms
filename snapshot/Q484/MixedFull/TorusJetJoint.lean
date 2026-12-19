import Q484.MixedFull.TorusJetEnvelope
import Q484.MixedFull.TorusJetWeightHeight

namespace Q484.Mixed
open MvPolynomial Q484.Local
set_option maxHeartbeats 1000000

theorem torusJetPolynomialJoint {F I T Ω G : Type} [Field F] [NumberField F]
    [Fintype I] [Fintype T] {d : ℕ}
    (J cut N D : ℕ) (A H : ℝ) (row : G → ℕ) (ζ : G → T → Fˣ) (χ : Ω → T → ℤ)
    (W : Ω → G → Fin d → MvPolynomial (I ⊕ T) F)
    (hN : 0 < N) (hrow : ∀ y, row y ≤ N) (hζ : ∀ y i, (ζ y i : F) ^ N = 1)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A)
    (hw : ∀ u y i, (W u y i).totalDegree ≤ D)
    (hW : jointEnvelope (K := F) (fun z => ∃ u y i m, (W u y i).coeff m = z) H) :
    jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (torusJetPolynomial I (row y) N (ζ y) (χ u) (W u y) k cut).coeff m = z)
      ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A)) +
        (J * (H + Real.log (2 * ((D : ℝ) + 1) ^ Fintype.card (I ⊕ T))) + Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I ⊕ T))) := by
  exact torusJetPolynomialEnvelope J cut N D A _ row ζ χ W hN hrow hζ hχ hw
    (torusJetWeight_joint W J D H hw hW)

end Q484.Mixed
