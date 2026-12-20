import Mathlib

namespace Q484.AddGauss

/-- Both changes of coordinates send the smaller closed ball strictly inside
the original ball. The radius is independent of the vector. -/
theorem n7_change_frame_closed_ball {K E : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] (A : E ≃L[K] E)
    (r : ℝ) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧
      ∀ x : E, ‖x‖ ≤ s → ‖A x‖ < r ∧ ‖A.symm x‖ < r := by
  let M : ℝ := 1 + ‖A.toContinuousLinearMap‖ + ‖A.symm.toContinuousLinearMap‖
  have h₁ := norm_nonneg A.toContinuousLinearMap
  have h₂ := norm_nonneg A.symm.toContinuousLinearMap
  have hm : 1 ≤ M := by unfold M; linarith
  have hp : 0 < M := lt_of_lt_of_le one_pos hm
  have h : M * (r / (2 * M)) = r / 2 := by field_simp
  have hs : 0 < r / (2 * M) := by positivity
  have bound (f : E →L[K] E) (hf : ‖f‖ ≤ M) (x : E)
      (hx : ‖x‖ ≤ r / (2 * M)) : ‖f x‖ < r := by
    calc
      ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ M * (r / (2 * M)) := mul_le_mul hf hx (norm_nonneg _) hp.le
      _ = r / 2 := h
      _ < r := by linarith
  refine ⟨_, hs, ?_, ?_⟩
  · have ht := mul_le_mul_of_nonneg_right hm hs.le
    linarith
  · intro x hx
    exact ⟨bound A.toContinuousLinearMap (by unfold M; linarith) x hx,
      bound A.symm.toContinuousLinearMap (by unfold M; linarith) x hx⟩

end Q484.AddGauss
