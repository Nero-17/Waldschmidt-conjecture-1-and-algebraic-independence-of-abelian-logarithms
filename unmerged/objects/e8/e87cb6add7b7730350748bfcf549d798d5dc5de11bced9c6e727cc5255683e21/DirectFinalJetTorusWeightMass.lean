import Q484.SignedFull.DirectFinalJetTorusMass
import Q484.SignedFull.DirectFinalJetTorus
import Q484.SignedFull.DirectFinalJetMass

namespace Q484.Signed.Direct
open Q484.Crystal Q484.HeightGrid MvPolynomial
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
variable {I T S F : Type} [Field F] [CharZero F] [Fintype T] [DecidableEq (Col I T)] {n : ℕ}
    (σ : F →ₐ[ℚ] ℂ) (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : T → I)
    (χ q₀ : I → MvPolynomial (FinalParam I T S) F)
    (e : Fin n ≃ Col I T) (a : T → ℤ)

theorem finalJetTorusWeight_mass {H : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ i, nodeMass σ 1 (χ i) ≤ H) (hq : ∀ i, nodeMass σ 1 (q₀ i) ≤ H)
    (i : Fin n) :
    nodeMass σ 1 (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i) ≤
      (∑ t, |(a t : ℝ)|)*(2*(1+(n₀:ℝ)+H)) := by
  unfold finalJetTorusWeight
  exact jetTorusLinearMass σ a _ fun t =>
    finalJetMatrix_mass σ curve u₀ n₀ row col χ q₀ hH hχ hq (.center t) (e i)

theorem finalJetTorusProduct_mass {H : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ i, nodeMass σ 1 (χ i) ≤ H) (hq : ∀ i, nodeMass σ 1 (q₀ i) ≤ H)
    (z : F) (k : Fin n → ℕ) {J : ℕ} (hk : (∑ i, k i) ≤ J) :
    nodeMass σ 1 (C z * ∏ i, finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i ^ k i *
      C (((k i).factorial : F)⁻¹)) ≤
      ‖σ z‖ * max 1 ((∑ t, |(a t : ℝ)|)*(2*(1+(n₀:ℝ)+H)))^J := by
  refine (gridNodeMul σ _ _).trans (mul_le_mul (gridNodeConst σ z) ?_
    (nodeMass_pos₀ _ _ _) (norm_nonneg _))
  exact jetTorusProductMass σ (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a)
    k hk (le_max_left _ _) fun i =>
      (finalJetTorusWeight_mass σ curve u₀ n₀ row col χ q₀ e a hH hχ hq i).trans (le_max_right _ _)

theorem finalJetTorusPolynomial_mass {H : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ i, nodeMass σ 1 (χ i) ≤ H) (hq : ∀ i, nodeMass σ 1 (q₀ i) ≤ H)
    (ρ : T → Fˣ) (k : Fin n → ℕ) {J : ℕ} (hk : (∑ i, k i) ≤ J) :
    nodeMass σ 1 (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ k) ≤
      ‖σ (∏ t, (ρ t : F)^a t)‖ * max 1 ((∑ t, |(a t : ℝ)|)*(2*(1+(n₀:ℝ)+H)))^J := by
  unfold finalJetTorusPolynomial
  exact finalJetTorusProduct_mass σ curve u₀ n₀ row col χ q₀ e a hH hχ hq _ k hk

#print axioms finalJetTorusPolynomial_mass
end Q484.Signed.Direct

