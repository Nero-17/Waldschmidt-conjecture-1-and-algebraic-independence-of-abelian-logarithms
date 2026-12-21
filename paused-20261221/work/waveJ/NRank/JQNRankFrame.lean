import JQNRankChar
open scoped TensorProduct
namespace Q484.PositiveSection
set_option maxHeartbeats 900000

theorem frame_power_on_ball {M : ℕ} {r L a b δ : ℝ}
    (hM : 1 ≤ (M : ℝ)) (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 < b)
    (hd : δ ≤ r / (M : ℝ)) (hlip : Real.log a - Real.log b ≤ L * δ) :
    (a / b) ^ M ≤ Real.exp (L * r) := by
  have hp : 0 < (M : ℝ) := by linarith
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_div ha.ne' hb.ne', Real.log_exp]
  have hδ := (le_div_iff₀ hp).mp hd
  have h1 := mul_le_mul_of_nonneg_left hlip hp.le
  have h2 := mul_le_mul_of_nonneg_left hδ hL
  linarith

theorem cutoff_uniform_frame {F B I : Type} [Field F] [Algebra F ℂ] [CommRing B]
    [Algebra F B] [Fintype I] (z : I → B)
    (f cut v : (B →ₐ[F] ℂ) → ℂ) (M g c : ℕ) {η W V U A L C K D T Y : ℝ}
    (hη : 0 < η) (hsmall : 2 * η ≤ 1) (hM : 1 ≤ (M : ℝ))
    (ha : 0 ≤ A) (hl : 0 ≤ L) (hc : 0 ≤ C) (hw : 0 ≤ W) (hk : 0 < K)
    (ht : 1 ≤ T) (hy : D ≤ Y) (hl' : C * L ≤ Y) (ha' : C * (Real.sqrt K)⁻¹ * A ≤ Y)
    (hd : W ≤ A * η⁻¹ * (2 * η) ^ M * Real.exp (D * T * (η ^ c)⁻¹))
    (hs : V ≤ (Real.sqrt (K * M))⁻¹ * W)
    (r C₀ Λ : ℝ) (hr : 0 < r) (hΛ : 0 ≤ Λ) (hC : C = (Real.exp (Λ * r) * C₀) * (r ^ g)⁻¹)
    (hc₀ : 0 ≤ C₀) (hv : 0 ≤ V)
    (hm : ∀ x, 4 * η ≤ ‖frame z x‖ → ∃ a b δ : ℝ, 0 < a ∧ 0 < b ∧
      δ ≤ r / (M : ℝ) ∧ Real.log a - Real.log b ≤ Λ * δ ∧
      ‖v x‖ ^ 2 * (r / (M : ℝ)) ^ (2 * g) ≤ ((a / b) ^ M * C₀ * V) ^ 2)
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
  refine cutoff_uniform_submean z f cut v M g c hη hsmall hM ha hl hc hw hk ht hy hl' ha'
    hd hs r (Real.exp (Λ * r) * C₀) hr hC (by positivity) hv ?_ hu hcut halg
  intro x hx
  obtain ⟨a,b,δ,ha₁,hb₁,hδ,hlip,hbound⟩ := hm x hx
  have hratio := frame_power_on_ball hM hΛ ha₁ hb₁ hδ hlip
  exact hbound.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hc₀) hv) 2)

end Q484.PositiveSection
