import Q484.Local.ReceivingCorrection

namespace Q484.Local

/-- At a receiving place the interpolation factor is fixed across samples.
The error bound has no factor depending on the matrix dimension. -/
theorem moving_corrected_operator {K I J D S : Type*} [NormedField K]
    [Fintype I] [Fintype J] [Fintype D] [DecidableEq J]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (r c : I ≃ J) (original : Matrix I I K) (sample : S → Matrix I I K)
    (U : Matrix J D K) (V : Matrix D J K)
    {B ε R : ℝ} (hb : 0 ≤ B) (he : 0 ≤ ε) (hr : 0 ≤ R)
    (hu : ∀ i k, ‖U i k‖ ≤ 1) (hv : ∀ k j, ‖V k j‖ ≤ R)
    (ho : ∀ i j, ‖original i j‖ ≤ B)
    (ht : ∀ s i j, ‖(original - sample s) i j‖ ≤ ε) :
    let factor := (1 - U * V : Matrix J J K).submatrix r c
    (∀ i j, ‖(original * factor) i j‖ ≤ B * max 1 R) ∧
    ∀ s i j, ‖(sample s * factor) i j‖ ≤ max B ε * max 1 R ∧
      ‖(original * factor - sample s * factor) i j‖ ≤ ε * max 1 R := by
  intro factor
  have bound (A : Matrix I I K) (M : ℝ) (hm : 0 ≤ M)
      (ha : ∀ i j, ‖A i j‖ ≤ M) (i j : I) :
      ‖(A * factor) i j‖ ≤ M * max 1 R := by
    rw [Matrix.mul_apply]
    apply receiving_sum ultra _ (mul_nonneg hm (hr.trans (le_max_right _ _)))
    intro k
    rw [norm_mul]
    exact mul_le_mul (ha i k)
      (receiving_factor_bound ultra U V hr hu hv (r k) (c j)) (norm_nonneg _) hm
  refine ⟨bound original B hb ho, ?_⟩
  intro s i j
  constructor
  · apply bound (sample s) _ (hb.trans (le_max_left _ _)) _ i j
    intro a b
    have h := ultra (original a b) (-((original - sample s) a b))
    rw [Matrix.sub_apply, norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at h
    exact h.trans (max_le_max (ho a b) (ht s a b))
  · rw [← Matrix.sub_mul]
    exact bound _ ε he (ht s) i j

end Q484.Local
