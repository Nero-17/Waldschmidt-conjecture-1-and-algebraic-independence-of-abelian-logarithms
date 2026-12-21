import JMAppSample
namespace Q484.JAppHetero
theorem energy_product (E c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (step : ∀ i, E (i+1) ≤ c i * E i) (n : ℕ) :
    E n ≤ E 0 * ∏ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact (step n).trans ((mul_le_mul_of_nonneg_left ih (hc n)).trans_eq (by ring))

theorem energy_good_sample {P S J : Type*} [Fintype P] [Fintype S] [Fintype J]
    [Nonempty P] [Nonempty S] (tail : P → S → J → ℝ) (E c : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (step : ∀ i, E (i+1) ≤ c i * E i) (n : ℕ)
    (h : (∑ p, ∑ s, ∑ j, (tail p s j)^2) /
      ((Fintype.card P : ℝ) * Fintype.card S) = E n) :
    ∃ p s, Real.sqrt (∑ j, (tail p s j)^2) ≤
      Real.sqrt (E 0 * ∏ i ∈ Finset.range n, c i) := by
  obtain ⟨p,s,hs⟩ := select_joint_sample (fun p s => ∑ j, (tail p s j)^2) _
    (h.le.trans (energy_product E c hc step n))
  exact ⟨p,s,Real.sqrt_le_sqrt hs⟩
end Q484.JAppHetero
