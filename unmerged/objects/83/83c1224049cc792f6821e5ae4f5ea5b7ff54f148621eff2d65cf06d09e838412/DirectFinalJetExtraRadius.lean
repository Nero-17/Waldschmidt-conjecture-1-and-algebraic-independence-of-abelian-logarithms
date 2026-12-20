import Q484.SignedFull.DirectFinalJetExtraMass
import Q484.SignedFull.DirectFinalJetExtraDegree

namespace Q484.Signed.Direct
open Q484.Crystal Q484.HeightGrid
set_option backward.isDefEq.respectTransparency true
variable {I T S F : Type} [Field F] [CharZero F] {n J : ℕ}
    [Fintype T] [DecidableEq (Col I T)]
    (σ : F →ₐ[ℚ] ℂ) (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : T → I)
    (χ q₀ : I → MvPolynomial (FinalParam I T S) F)
    (e : Fin n ≃ Col I T) (a : T → ℤ)

theorem finalJetExtra_torus_radius {H : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ i, nodeMass σ 1 (χ i) ≤ H) (hq : ∀ i, nodeMass σ 1 (q₀ i) ≤ H)
    (hdχ : ∀ i, (χ i).totalDegree ≤ 1) (hdq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (ρ : T → Fˣ) (x : F) (r R : ℕ) (hR : 1 ≤ R) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    nodeMass σ R (finalJetExtra e x r
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ) k) ≤
      ((J:ℝ)+1)^n * (1+‖σ x‖)^r *
        (‖σ (∏ t, (ρ t : F)^a t)‖ * max 1 ((∑ t, |(a t : ℝ)|)*(2*(1+(n₀:ℝ)+H)))^J) * (R:ℝ)^J := by
  letI : Fintype (Col I T) := Fintype.ofEquiv (Fin n) e
  have hd := finalJetExtra_degree e x r _
    (finalJetTorusPolynomial_degree curve u₀ n₀ row col χ q₀ e a ρ hdχ hdq) k hk
  exact (nodeMass_scale σ R hR _ hd).trans (mul_le_mul_of_nonneg_right
    (finalJetExtra_torus_mass σ curve u₀ n₀ row col χ q₀ e a hH hχ hq ρ x r k hk) (by positivity))

#print axioms finalJetExtra_torus_radius
end Q484.Signed.Direct

