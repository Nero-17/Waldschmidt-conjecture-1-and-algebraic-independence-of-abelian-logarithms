import Mathlib

namespace Q484.Unnumbered

/-- ATG p. 74, specialized to the two-site matrix estimate in Appendix B. -/
theorem u31_precision_matrix {ι : Type*} [DecidableEq ι] {E : ℕ}
    (C : Matrix ι ι ℝ)
    (h : ∀ i j, ∃ a : ℤ,
      |(1 : Matrix ι ι ℝ) i j - C i j - (2 : ℝ) ^ (20 * E) * a| ≤
        1 / (2 : ℝ) ^ (18 * E)) :
    ∃ G L : Matrix ι ι ℝ, 1 = C + G + L ∧
      (∀ i j, ∃ a : ℤ, G i j = (2 : ℝ) ^ (4 * E) * a) ∧
      (∀ i j, |L i j| ≤ 1 / (2 : ℝ) ^ (4 * E)) := by
  classical
  choose a ha using h
  let G : Matrix ι ι ℝ := Matrix.of fun i j => (2 : ℝ) ^ (20 * E) * a i j
  refine ⟨G, 1 - C - G, ?_, ?_, ?_⟩
  · abel
  · intro i j
    refine ⟨(2 : ℤ) ^ (16 * E) * a i j, ?_⟩
    change (2 : ℝ) ^ (20 * E) * (a i j : ℝ) = _
    push_cast
    rw [show 20 * E = 4 * E + 16 * E by omega, pow_add, mul_assoc]
  · intro i j
    change |(1 : Matrix ι ι ℝ) i j - C i j - (2 : ℝ) ^ (20 * E) * a i j| ≤ _
    exact (ha i j).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show 4 * E ≤ 18 * E by omega)))

end Q484.Unnumbered
