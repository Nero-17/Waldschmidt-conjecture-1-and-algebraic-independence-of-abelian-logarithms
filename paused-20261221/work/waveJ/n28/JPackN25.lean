import Mathlib

namespace Q484.N25

theorem simultaneous_truncation {K I : Type*} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset I) (f g : I → K) (B : I → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (hf : ∀ i, ‖f i‖ ≤ B i) (hg : ∀ i, ‖g i‖ ≤ B i)
    (herr : ∀ i, ‖f i - g i‖ ≤ ε * B i) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ε * ∏ i ∈ s, B i := by
  classical
  have hprod (t : Finset I) : ‖∏ j ∈ t, f j‖ ≤ ∏ j ∈ t, B j := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ht =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, norm_mul]
      exact mul_le_mul (hf j) ht (norm_nonneg _) ((norm_nonneg _).trans (hf j))
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    apply (ultra _ _).trans
    apply max_le
    · rw [norm_mul, ← mul_assoc]
      exact mul_le_mul (herr i) (hprod s) (norm_nonneg _)
        ((norm_nonneg _).trans (herr i))
    · rw [norm_mul, mul_left_comm ε]
      exact mul_le_mul (hg i) ih (norm_nonneg _) ((norm_nonneg _).trans (hg i))

end Q484.N25
