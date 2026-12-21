import Q484.PositiveSection.Approximate
import Q484.PositiveSection.FW
open scoped TensorProduct
namespace Q484.PositiveSection
set_option maxHeartbeats 900000
theorem cutoff_uniform_bounds {F B I : Type} [Field F] [Algebra F ℂ] [CommRing B]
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
    let H := Y * (M : ℝ)^g * Real.exp (Y * T * (η ^ c)⁻¹)
    ∃ s : B ⊗[F] ℂ,
      (∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ H * (1 + η⁻¹)) ∧
      ∀ x, 4 * η ≤ ‖frame z x‖ →
        ‖(chartEval x s * frame z x ^ M) / frame z x ^ M - f x‖ ≤
          H * η⁻¹ * (1/2 : ℝ)^M := by
  intro H
  obtain ⟨s, err, sup⟩ := approximate (fun (s : B ⊗[F] ℂ) x => chartEval x s * frame z x ^ M)
    (frame z) f cut v M g hη hsmall hM ha hl hc (Real.exp_pos _).le hw hk hd hs hm hu hcut halg
  have ht' : 0 ≤ T := by linarith
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hy ht') (inv_nonneg.mpr (pow_nonneg hη.le c)))
  have hY : 0 ≤ Y := (mul_nonneg hc hl).trans hl'
  refine ⟨s, fun x => (sup x).trans ?_, fun x hx => (err x hx).trans ?_⟩
  · calc
      _ = (C * L + C * (Real.sqrt K)⁻¹ * A * η⁻¹) * (M : ℝ)^g *
          Real.exp (D * T * (η ^ c)⁻¹) := by ring
      _ ≤ (Y + Y * η⁻¹) * (M : ℝ)^g * Real.exp (Y * T * (η ^ c)⁻¹) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (add_le_add hl' (mul_le_mul_of_nonneg_right ha' (by positivity))) (by positivity))
          hexp (by positivity) (by positivity)
      _ = _ := by unfold H; ring
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ Y * (M : ℝ)^g * η⁻¹ * Real.exp (Y * T * (η ^ c)⁻¹) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ha' (by positivity)) (by positivity))
          hexp (by positivity) (by positivity)
      _ = _ := by unfold H; ring
end Q484.PositiveSection
