import N28Finite

namespace Q484.N28Finite
variable {K : Type*} [NormedField K] [CharZero K]

theorem uniformWeights (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a : K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ,
      ‖(2 * a * (a - 1))⁻¹‖ ≤ B ∧
      ‖-(2 * (2 * a - 1)) / (2 * a * (a - 1)) * n‖ ≤ B ∧
      ‖-(2 : K) / (2 * a * (a - 1)) * n * ((n-1 : ℕ) : K)‖ ≤ B ∧
      ‖-(1 : K) / 2‖ ≤ B := by
  have hn : ∀ n : ℕ, ‖(n : K)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (ultra _ _).trans (max_le ih (by simp))
  have step (x : K) (n : ℕ) : ‖x * n‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hn n)
  let c := 2 * a * (a - 1)
  refine ⟨max (max 1 ‖c⁻¹‖) (max ‖-(2 * (2 * a - 1)) / c‖
    (max ‖-(2 : K) / c‖ ‖-(1 : K) / 2‖)), ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  intro n
  refine ⟨?_, (step _ n).trans ?_, (step _ (n-1)).trans ((step _ n).trans ?_), ?_⟩
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem localLegendreBound (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a : K) (h0 : a ≠ 0) (h1 : a ≠ 1) (u v : ℕ → K) (M : ℝ)
    (hu : ‖u 0‖ ≤ M) (hv : ‖v 0‖ ≤ M)
    (hf : ∀ n : ℕ, 2 * a * (a - 1) * u (n+1) +
        2 * (2 * a - 1) * n * u n +
        2 * n * ((n - 1 : ℕ) : K) * u (n-1) = v n)
    (hg : ∀ n, 2 * v (n+1) = -u n) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n, ‖u n‖ ≤ M * B ^ n ∧ ‖v n‖ ≤ M * B ^ n := by
  obtain ⟨B, hB, hw⟩ := uniformWeights ultra a
  refine ⟨B, hB, local_bound ultra u v (fun _ => (2 * a * (a - 1))⁻¹)
    (fun n => -(2 * (2 * a - 1)) / (2 * a * (a - 1)) * n)
    (fun n => -(2 : K) / (2 * a * (a - 1)) * n * ((n-1 : ℕ) : K))
    (-(1 : K) / 2) M B ((norm_nonneg _).trans hu)
    hB hu hv (fun n => (hw n).1) (fun n => (hw n).2.1)
      (fun n => (hw n).2.2.1) (hw 0).2.2.2 ?_ ?_⟩
  · intro n
    have ha : a - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [← hf n]
    field_simp
    <;> ring
  · intro n
    linear_combination (hg n) / 2

end Q484.N28Finite
