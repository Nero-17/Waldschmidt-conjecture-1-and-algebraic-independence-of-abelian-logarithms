import Mathlib

namespace Q484.CrystalFull

theorem jetShiftSum {K : Type*} [NormedField K] [CompleteSpace K]
    {r C : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 ≤ C)
    (f : ℕ → K) (hf : ∀ m : ℕ, ‖f m‖ ≤ C * ((m : ℝ) + 1) * r^m) :
    Summable f ∧ ‖∑' m, f m‖ ≤ C / (1-r)^2 := by
  have h : 0 < 1-r := sub_pos.mpr hr'
  let a (m : ℕ) := C * (1 + (m : ℝ) * (1-r)) * r^m / (1-r)^2
  have step (m : ℕ) : C * ((m : ℝ) + 1) * r^m = a m - a (m+1) := by
    unfold a
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have bound (n : ℕ) : ∑ m ∈ Finset.range n, ‖f m‖ ≤ C / (1-r)^2 := by
    calc
      _ ≤ ∑ m ∈ Finset.range n, (a m - a (m+1)) :=
        Finset.sum_le_sum fun m _ => (hf m).trans_eq (step m)
      _ = a 0 - a n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      _ ≤ a 0 := sub_le_self _ (by unfold a; positivity)
      _ = _ := by simp [a]
  have hs : Summable (fun m => ‖f m‖) := by
    suffices hb : ∀ s : Finset ℕ, ∑ m ∈ s, ‖f m‖ ≤ C / (1-r)^2 from
      summable_of_sum_le (fun m => norm_nonneg _) hb
    intro s
    refine le_trans ?_ (bound (s.sup id + 1))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    · exact fun m _ _ => norm_nonneg _
  exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans
    (le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall bound))⟩

end Q484.CrystalFull
