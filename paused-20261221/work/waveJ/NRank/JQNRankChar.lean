import JPNRankChar
import Q484.Charts25.CutoffBounds
open scoped TensorProduct
namespace Q484.PositiveSection
set_option maxHeartbeats 900000
theorem submean_radius_factor {g M : ℕ} {r C V x : ℝ}
    (hr : 0 < r) (hM : 1 ≤ (M : ℝ))
    (h : x ≤ C * ((r / (M : ℝ)) ^ g)⁻¹ * V) :
    x ≤ (C * (r ^ g)⁻¹) * (M : ℝ) ^ g * V := by
  calc
    _ ≤ _ := h
    _ = _ := by rw [div_pow, inv_div, div_eq_mul_inv]; ring
theorem submean_square_to_radius {g M : ℕ} {r C V x : ℝ}
    (hr : 0 < r) (hM : 1 ≤ (M : ℝ)) (hc : 0 ≤ C) (hv : 0 ≤ V)
    (h : x ^ 2 * (r / (M : ℝ)) ^ (2 * g) ≤ (C * V) ^ 2) :
    x ≤ C * ((r / (M : ℝ)) ^ g)⁻¹ * V := by
  have hp : 0 < (M : ℝ) := by linarith
  have hpow : 0 < (r / (M : ℝ)) ^ g := by positivity
  rw [Nat.mul_comm 2 g, pow_mul, ← mul_pow] at h
  have hle : x * (r / (M : ℝ)) ^ g ≤ C * V := by
    nlinarith [mul_nonneg hc hv]
  calc
    _ ≤ C * V / (r / (M : ℝ)) ^ g := (le_div_iff₀ hpow).mpr hle
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem cutoff_uniform_submean {F B I : Type} [Field F] [Algebra F ℂ] [CommRing B]
    [Algebra F B] [Fintype I] (z : I → B)
    (f cut v : (B →ₐ[F] ℂ) → ℂ) (M g c : ℕ) {η W V U A L C K D T Y : ℝ}
    (hη : 0 < η) (hsmall : 2 * η ≤ 1) (hM : 1 ≤ (M : ℝ))
    (ha : 0 ≤ A) (hl : 0 ≤ L) (hc : 0 ≤ C) (hw : 0 ≤ W) (hk : 0 < K)
    (ht : 1 ≤ T) (hy : D ≤ Y) (hl' : C * L ≤ Y) (ha' : C * (Real.sqrt K)⁻¹ * A ≤ Y)
    (hd : W ≤ A * η⁻¹ * (2 * η) ^ M * Real.exp (D * T * (η ^ c)⁻¹))
    (hs : V ≤ (Real.sqrt (K * M))⁻¹ * W)
    (r C₀ : ℝ) (hr : 0 < r) (hC : C = C₀ * (r ^ g)⁻¹)
    (hc₀ : 0 ≤ C₀) (hv : 0 ≤ V)
    (hm : ∀ x, 4 * η ≤ ‖frame z x‖ → ‖v x‖ ^ 2 * (r / (M : ℝ)) ^ (2 * g) ≤ (C₀ * V) ^ 2)
    (hu : U ≤ L * Real.exp (D * T * (η ^ c)⁻¹))
    (hcut : ∀ x, 2 * η ≤ ‖frame z x‖ → cut x = 1)
    (halg : ∃ s : B ⊗[F] ℂ, (∀ x, chartEval x s * frame z x ^ M =
      cut x * f x * frame z x ^ M - v x) ∧
      ∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ C * (M : ℝ) ^ g * (U + V)) :
    ∀ (R m : ℝ) (b t d : ℕ), η = (R ^ b)⁻¹ → 1 ≤ R → 1 ≤ m → T ≤ m →
    4 * (Y + 1) ≤ R * Real.log 2 →
    max (b * (c + 1)) t + 1 ≤ d → M = ⌈m * R ^ d⌉₊ →
    Real.log Y + (g : ℝ) * Real.log (8 * ((g : ℝ) + 1) / Real.log 2)
      ≤ (M : ℝ) * (Real.log 2 / 8) →
    let H := Y * (M : ℝ)^g * Real.exp (Y * T * (η ^ c)⁻¹)
    ∃ s : B ⊗[F] ℂ,
      (∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ H * (1 + η⁻¹)) ∧
      ∀ x, 4 * η ≤ ‖frame z x‖ →
        ‖(chartEval x s * frame z x ^ M) / frame z x ^ M - f x‖ ≤
          Real.exp (- (m * R ^ t)) := by
  refine cutoff_uniform_power z f cut v M g c hη hsmall hM ha hl hc hw hk ht hy hl' ha' hd hs ?_ hu hcut halg
  intro x hx
  rw [hC]
  exact submean_radius_factor hr hM (submean_square_to_radius hr hM hc₀ hv (hm x hx))

end Q484.PositiveSection

