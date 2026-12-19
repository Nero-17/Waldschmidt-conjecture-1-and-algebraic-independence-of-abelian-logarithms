import Mathlib

namespace Q484.Unnumbered

/-- ATG §15, original frame: retain the same matrix at precision 4E. -/
theorem appBExec00Reduce {E d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ i j, ∃ a : ℤ, |(1 : Matrix (Fin d) (Fin d) ℝ) i j - C i j -
      (2:ℝ)^(20*E) * a| ≤ 1/(2:ℝ)^(18*E)) :
    ∃ G L : Matrix (Fin d) (Fin d) ℝ, 1 = C + G + L ∧
      (∀ i j, ∃ a : ℤ, G i j = (2:ℝ)^(4*E) * a) ∧
      (∀ i j, |L i j| ≤ 1/(2:ℝ)^(4*E)) := by
  choose a ha using h
  let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (2:ℝ)^(20*E) * a i j
  refine ⟨G, 1 - C - G, by abel, ?_, ?_⟩
  · intro i j
    refine ⟨2^(16*E) * a i j, ?_⟩
    change (2:ℝ)^(20*E) * a i j = _
    push_cast
    rw [show 20*E = 4*E + 16*E by omega, pow_add, mul_assoc]
  · intro i j
    rw [Matrix.sub_apply, Matrix.sub_apply]
    exact (ha i j).trans (one_div_le_one_div_of_le
      (by positivity : 0 < (2:ℝ)^(4*E))
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 4*E ≤ 18*E by omega)))

#print axioms appBExec00Reduce
end Q484.Unnumbered
