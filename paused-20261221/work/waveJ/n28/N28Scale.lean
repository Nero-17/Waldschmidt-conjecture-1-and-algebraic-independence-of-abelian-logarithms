import N28Unique
import N28Weights
import N28Rec

namespace Q484.N28
variable {K : Type*} [NormedField K] [CharZero K]

theorem scaledTaylorBound (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {a : K} (h0 : a ≠ 0) (h1 : a ≠ 1) {u v : ℕ → K}
    (h : LegendreTaylor a u v) {M : ℝ} (hu : ‖u 0‖ ≤ M) (hv : ‖v 0‖ ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ,
      ‖(n.factorial : K) * u n‖ ≤ M * B ^ n ∧
      ‖(n.factorial : K) * v n‖ ≤ M * B ^ n := by
  refine Q484.N28Finite.localLegendreBound ultra a h0 h1
    (fun n => (n.factorial : K) * u n) (fun n => (n.factorial : K) * v n)
    M (by simpa using hu) (by simpa using hv) ?_ ?_
  · intro n
    have hp : (n : K) * ((n-1 : ℕ) : K) * ((n-1).factorial : K) =
        ((n-1 : ℕ) : K) * (n.factorial : K) := by
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
        ring
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    linear_combination (n.factorial : K) * (h n).1 + 2 * u (n-1) * hp
  · intro n
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    linear_combination (n.factorial : K) * (h n).2

theorem scaledColumns (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {a : K} (h0 : a ≠ 0) (h1 : a ≠ 1) (e : K) :
    ∃ (f df g dg : ℕ → K) (B : ℝ), LegendreTaylor a f df ∧ LegendreTaylor a g dg ∧
      f 0 = 1 ∧ g 0 = 0 ∧ df 0 = e ∧ dg 0 = 1 ∧ 1 ≤ B ∧
      ∀ n : ℕ, ∀ u ∈ [f, df, g, dg],
        ‖(n.factorial : K) * u n‖ ≤ max 1 ‖e‖ * B ^ n := by
  obtain ⟨f, df, g, dg, hf, hg, hf0, hg0, hdf, hdg⟩ := legendreTaylor_columns h0 h1 e
  have hM : 1 ≤ max 1 ‖e‖ := le_max_left _ _
  have hM0 : 0 ≤ max 1 ‖e‖ := zero_le_one.trans hM
  obtain ⟨R, hr, hR⟩ := scaledTaylorBound ultra h0 h1 hf (M := max 1 ‖e‖)
    (by simpa [hf0] using hM) (by rw [hdf]; exact le_max_right _ _)
  obtain ⟨S, hs, hS⟩ := scaledTaylorBound ultra h0 h1 hg (M := max 1 ‖e‖)
    (by simpa [hg0] using hM0) (by simpa [hdg] using hM)
  refine ⟨f, df, g, dg, max R S, hf, hg, hf0, hg0, hdf, hdg, hr.trans (le_max_left _ _), ?_⟩
  intro n u hu
  have r := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hr) (le_max_left R S) n) hM0
  have s := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hs) (le_max_right R S) n) hM0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact (hR n).1.trans r
  · exact (hR n).2.trans r
  · exact (hS n).1.trans s
  · exact (hS n).2.trans s

end Q484.N28
