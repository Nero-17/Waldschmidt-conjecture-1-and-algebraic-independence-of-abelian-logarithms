import JMNRankChar
import Q484.Charts25.CutoffBounds
open scoped TensorProduct
namespace Q484.PositiveSection
set_option maxHeartbeats 900000
theorem cutoff_uniform_power {F B I : Type} [Field F] [Algebra F ℂ] [CommRing B]
    [Algebra F B] [Fintype I] (z : I → B)
    (f cut v : (B →ₐ[F] ℂ) → ℂ) (M g c : ℕ) {η W V U A L C K D T Y : ℝ}
    (hη : 0 < η) (hsmall : 2 * η ≤ 1) (hM : 1 ≤ (M : ℝ))
    (ha : 0 ≤ A) (hl : 0 ≤ L) (hc : 0 ≤ C) (hw : 0 ≤ W) (hk : 0 < K)
    (ht : 1 ≤ T) (hy : D ≤ Y) (hl' : C * L ≤ Y) (ha' : C * (Real.sqrt K)⁻¹ * A ≤ Y)
    (hd : W ≤ A * η⁻¹ * (2 * η) ^ M * Real.exp (D * T * (η ^ c)⁻¹))
    (hs : V ≤ (Real.sqrt (K * M))⁻¹ * W)
    (hm : ∀ x, 4 * η ≤ ‖frame z x‖ → ‖v x‖ ≤ C * (M : ℝ) ^ g * V)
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
  intro R m b t d heta hR hm1 hTm hscale hdexp hceil hfixed H
  have hmpos : 0 < m := by linarith
  have hRpos : 0 < R := by linarith
  have hY : 0 ≤ Y := (mul_nonneg hc hl).trans hl'
  have hMceil : m * R ^ d ≤ (M : ℝ) := by
    rw [hceil]
    exact Nat.le_ceil _
  have hpow : ∀ a : ℕ, a + 1 ≤ d → m * R ^ (a + 1) ≤ (M : ℝ) := by
    intro a ha'
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR ha') hmpos.le).trans hMceil
  have haexp := hpow (b * (c + 1))
    ((Nat.add_le_add_right (le_max_left _ t) 1).trans hdexp)
  have htexp := hpow t
    ((Nat.add_le_add_right (le_max_right (b * (c + 1)) _) 1).trans hdexp)
  obtain ⟨s, sup, err⟩ := cutoff_uniform_moving z f cut v M g c hη hsmall hM
    ha hl hc hw hk ht hy hl' ha' hd hs hm hu hcut halg R m b heta hR hm1 hTm
    hscale haexp hfixed
  refine ⟨s, sup, fun x hx => (err x hx).trans (Real.exp_le_exp.mpr ?_)⟩
  rw [pow_succ, ← mul_assoc] at htexp
  have h1 := mul_le_mul_of_nonneg_right htexp (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have h2 := mul_le_mul_of_nonneg_left (show 2 ≤ R * Real.log 2 by linarith)
    (show 0 ≤ m * R ^ t by positivity)
  linarith

end Q484.PositiveSection
