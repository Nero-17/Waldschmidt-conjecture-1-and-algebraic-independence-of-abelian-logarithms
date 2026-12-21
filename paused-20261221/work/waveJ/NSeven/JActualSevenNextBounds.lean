import Mathlib
namespace Q484
theorem jet_derivative_error_support {M : Type*} [AddCommGroup M]
    (f : ℕ → M) {n J T : ℕ} (hn : n < J)
    (hne : (∑ t ∈ Finset.range (T + 1), f (n + t)) -
      (∑ t ∈ (Finset.range (T + 1)).filter (fun t => n + t < J), f (n + t)) ≠ 0) :
    J - T ≤ n ∧ n < J := by
  refine ⟨?_, hn⟩
  by_contra h
  have heq : (Finset.range (T + 1)).filter (fun t => n + t < J) =
      Finset.range (T + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [heq, sub_self] at hne
  exact hne rfl

theorem actual_seven_saturation {K ι : Type*} [NormedField K] [Fintype ι] [Nonempty ι]
    (π x : K) (N : ℕ) (g b : ι → K)
    (hf : ∀ i, π ^ N * g i = x * b i) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖π ^ N‖ * Finset.univ.sup' Finset.univ_nonempty (fun i => ‖g i‖) ≤ ‖x‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖g i‖)
  rw [hi, ← norm_mul, hf i, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb i)

theorem actual_seven_block_product {K ι : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (s : Finset ι) (p b : ι → K) (d : K) (C : ℝ)
    (he : ∀ i ∈ s, p i = b i / d) (hc : ∀ i ∈ s, v (b i) ≤ C) :
    (∏ i ∈ s, v (p i)) ≤ (C / v d) ^ s.card := by
  calc
    _ ≤ ∏ _i ∈ s, C / v d := by
      apply Finset.prod_le_prod₀
      · exact fun i _ => v.nonneg _
      · intro i hi
        rw [he i hi, map_div₀]
        exact div_le_div_of_nonneg_right (hc i hi) (v.nonneg _)
    _ = _ := Finset.prod_const _
end Q484
