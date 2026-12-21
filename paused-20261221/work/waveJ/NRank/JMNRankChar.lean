import JLNRankChar
import Q484.Charts25.CutoffBounds
open scoped TensorProduct
namespace Q484.PositiveSection
set_option maxHeartbeats 900000
theorem cutoff_uniform_moving {F B I : Type} [Field F] [Algebra F ℂ] [CommRing B]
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
    ∀ (R m : ℝ) (b : ℕ), η = (R ^ b)⁻¹ → 1 ≤ R → 1 ≤ m → T ≤ m →
    4 * (Y + 1) ≤ R * Real.log 2 →
    m * R ^ (b * (c + 1) + 1) ≤ (M : ℝ) →
    Real.log Y + (g : ℝ) * Real.log (8 * ((g : ℝ) + 1) / Real.log 2)
      ≤ (M : ℝ) * (Real.log 2 / 8) →
    let H := Y * (M : ℝ)^g * Real.exp (Y * T * (η ^ c)⁻¹)
    ∃ s : B ⊗[F] ℂ,
      (∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ H * (1 + η⁻¹)) ∧
      ∀ x, 4 * η ≤ ‖frame z x‖ →
        ‖(chartEval x s * frame z x ^ M) / frame z x ^ M - f x‖ ≤
          Real.exp (-(M : ℝ) * Real.log 2 / 2) := by
  intro R m b heta hR hm1 hTm hscale hdegree hfixed H
  obtain ⟨s, sup, err⟩ := cutoff_uniform_bounds z f cut v M g c hη hsmall hM
    ha hl hc hw hk ht hy hl' ha' hd hs hm hu hcut halg
  refine ⟨s, sup, fun x hx => (err x hx).trans ?_⟩
  have hY : 0 ≤ Y := (mul_nonneg hc hl).trans hl'
  rcases hY.eq_or_lt with hzero | hpos
  · simp only [← hzero, zero_mul]
    exact (Real.exp_pos _).le
  · rw [heta]
    exact cutoff_tail_moving g c b hpos hR hm1 hTm hscale hdegree hfixed

end Q484.PositiveSection
