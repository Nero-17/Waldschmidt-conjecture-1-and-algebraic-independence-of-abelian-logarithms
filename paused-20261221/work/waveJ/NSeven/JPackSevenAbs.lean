import JPackSevenBoxIdentity
open Filter Topology
namespace Q484.PackSeven
noncomputable section

def alignedWeight (w c : ℂ) : ℂ := (‖w*c‖ : ℂ) / c

theorem alignedWeight_mul (w c : ℂ) : alignedWeight w c * c = (‖w*c‖ : ℂ) := by
  by_cases hc : c = 0
  · simp [hc, alignedWeight]
  · exact div_mul_cancel₀ _ hc

theorem alignedWeight_le (w c : ℂ) : ‖alignedWeight w c‖ ≤ ‖w‖ := by
  by_cases hc : c = 0
  · simp [hc, alignedWeight]
  · rw [alignedWeight, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), norm_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)] <;> exact le_rfl

theorem summable_of_aligned_shell {d L : ℕ} (hL : 1 ≤ L)
    (w c : (Fin d → ℤ) → ℂ)
    (hs : Summable (fun n => ‖∑ u ∈ integerShell d L n, alignedWeight (w u) (c u) * c u‖)) :
    Summable (fun u => ‖w u * c u‖) := by
  classical
  let F := fun u => ‖w u * c u‖
  have ht : Summable (fun n => ∑ u ∈ integerShell d L n, F u) := by
    have he (n : ℕ) : ‖∑ u ∈ integerShell d L n, alignedWeight (w u) (c u) * c u‖ =
        ∑ u ∈ integerShell d L n, F u := by
      simp_rw [alignedWeight_mul]
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    simpa only [he] using hs
  have hpart (N : ℕ) : (∑ u ∈ integerBox d (2^N*L), F u) =
      (∑ n ∈ Finset.range N, ∑ u ∈ integerShell d L n, F u) + ∑ u ∈ integerBox d L, F u := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_right_comm, ← ih,
        add_comm (∑ u ∈ integerBox d (2^n*L), F u) (∑ u ∈ integerShell d L n, F u)]
      symm
      apply Finset.sum_sdiff
      intro u hu
      apply mem_box.mpr
      intro i
      have hm : 2^n * L ≤ 2^(n+1) * L :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
      exact ((mem_box.mp hu) i).trans (by exact_mod_cast hm)
  refine summable_of_sum_le (fun _ => norm_nonneg _)
    (c := (∑' n, ∑ u ∈ integerShell d L n, F u) + ∑ u ∈ integerBox d L, F u) ?_
  intro s
  obtain ⟨N,hN⟩ := ((integerBox_tendsto d L hL).eventually (eventually_ge_atTop s)).exists
  refine (Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => norm_nonneg _)).trans ?_
  change (∑ u ∈ integerBox d (2^N*L), F u) ≤ _
  rw [hpart]
  exact add_le_add (ht.sum_le_tsum _ (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))) le_rfl

end
end Q484.PackSeven
