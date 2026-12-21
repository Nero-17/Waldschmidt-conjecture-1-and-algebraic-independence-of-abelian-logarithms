import Mathlib

namespace Q484.N28Finite

/-- The two entries are absolute values of factorial-normalized coefficients.
The third entry of the maximum is the previous first-row coefficient. -/
theorem factorial_bound (u v : ℕ → ℝ) (M B : ℝ)
    (hp : 0 ≤ M) (hB : 1 ≤ B) (hu : u 0 ≤ M) (hv : v 0 ≤ M)
    (first : ∀ n, u (n+1) ≤ B * max (v n) (max (u n) (u (n-1))))
    (second : ∀ n, v (n+1) ≤ B * u n) :
    ∀ n, u n ≤ M * B ^ n ∧ v n ≤ M * B ^ n := by
  have h : ∀ n, u n ≤ M * B ^ n ∧ v n ≤ M * B ^ n ∧
      u (n-1) ≤ M * B ^ n := by
    intro n
    induction n with
    | zero => simp [hu, hv]
    | succ n ih =>
      have hb : 0 ≤ B := le_trans zero_le_one hB
      have scale : B * (M * B ^ n) = M * B ^ (n+1) := by rw [pow_succ]; ring
      refine ⟨(first n).trans ?_, (second n).trans ?_, ?_⟩
      · rw [← scale]
        exact mul_le_mul_of_nonneg_left (max_le ih.2.1 (max_le ih.1 ih.2.2)) hb
      · rw [← scale]
        exact mul_le_mul_of_nonneg_left ih.1 hb
      · simp only [Nat.succ_sub_one]
        exact ih.1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hB (Nat.le_succ n)) hp)
  exact fun n => ⟨(h n).1, (h n).2.1⟩

/-- Apply the bound to the two rows after division by the leading coefficient.
The three weights in the first row include the two falling factorials. -/
theorem local_bound {K : Type*} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (u v a b c : ℕ → K) (d : K) (M B : ℝ)
    (hp : 0 ≤ M) (hB : 1 ≤ B) (hu : ‖u 0‖ ≤ M) (hv : ‖v 0‖ ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ B) (hb : ∀ n, ‖b n‖ ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ B) (hd : ‖d‖ ≤ B)
    (first : ∀ n, u (n+1) = a n * v n + (b n * u n + c n * u (n-1)))
    (second : ∀ n, v (n+1) = d * u n) :
    ∀ n, ‖u n‖ ≤ M * B ^ n ∧ ‖v n‖ ≤ M * B ^ n := by
  apply factorial_bound (fun n => ‖u n‖) (fun n => ‖v n‖) M B hp hB hu hv
  · intro n
    change ‖u (n+1)‖ ≤ B * max ‖v n‖ (max ‖u n‖ ‖u (n-1)‖)
    rw [first n]
    have step (x y : K) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤
        max ‖v n‖ (max ‖u n‖ ‖u (n-1)‖)) :
        ‖x * y‖ ≤ B * max ‖v n‖ (max ‖u n‖ ‖u (n-1)‖) := by
      rw [norm_mul]
      exact mul_le_mul hx hy (norm_nonneg _) (zero_le_one.trans hB)
    exact (ultra _ _).trans (max_le (step _ _ (ha n) (le_max_left _ _))
      ((ultra _ _).trans (max_le
        (step _ _ (hb n) ((le_max_left _ _).trans (le_max_right _ _)))
        (step _ _ (hc n) ((le_max_right _ _).trans (le_max_right _ _))))))
  · intro n
    change ‖v (n+1)‖ ≤ B * ‖u n‖
    rw [second n, norm_mul]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

end Q484.N28Finite
