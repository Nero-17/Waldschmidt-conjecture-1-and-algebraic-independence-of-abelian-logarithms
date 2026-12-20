import Q484.HeightFull.ChosenSignedTransport
import Q484.SignedFull.DirectFinalJetConvBudget

namespace Q484.JointCrystal
open Q484.Tensor MvPolynomial Q484.CrystalFull
variable {F K E V U : Type} [Field F] [NormedField K] [NormedField E]

theorem signed_pair_corrected (σ : F →+* K) (τ : K →+* E)
    (hτ : ∀ a, ‖τ a‖ = ‖a‖)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (hu : ∀ a b : E, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (idx : U → V) (x : V → K) (z : V → E) (hx : τ ∘ x = z)
    (raw lift : F) (target : E) (P C₀ : MvPolynomial U F) (M A Q fee : ℝ)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hraw : ‖σ raw‖ ≤ (2:ℝ)^M)
    (hfee : Q + Real.logb 2 (max 1 fee)/40 ≤ A)
    (h : ‖target - eval₂Hom (τ.comp σ) z (rename idx P)‖ ≤ (2:ℝ)^(-40*A)*fee)
    (he : ‖τ (σ raw) - target + eval₂Hom (τ.comp σ) z (rename idx (P - C₀)) - τ (σ lift)‖ ≤
      (2:ℝ)^(-40*Q)) :
    localPair ((2:ℝ)^M) ((2:ℝ)^(-40*Q)) (σ raw)
      (eval (x ∘ idx) (MvPolynomial.map σ (C₀ + C lift))) := by
  refine signed_pair_transport σ τ hτ ultra idx x z hx raw _ M Q Q 1 hM hQ hraw (by simp) ?_
  rw [mul_one]
  simp only [map_sub] at he
  simp only [map_add,rename_C,eval₂Hom_C,RingHom.comp_apply]
  have ht := h.trans (jetConvBudget_log hfee)
  have split := (hu _ _).trans (max_le ht he)
  convert split using 2
  abel

#print axioms signed_pair_corrected
end Q484.JointCrystal
