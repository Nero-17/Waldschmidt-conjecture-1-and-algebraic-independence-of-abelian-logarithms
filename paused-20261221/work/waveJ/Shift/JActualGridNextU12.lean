import Mathlib
namespace Q484.Tensor
theorem boxCommonLength {ι : Type} [Fintype ι] [Nonempty ι]
    (lengths : ι → ℕ) (H : ℕ)
    (hpos : ∀ i, 0 < lengths i) (hbound : ∀ i, lengths i ≤ H) :
    let L := Finset.univ.sup lengths
    (∀ i, lengths i ≤ L) ∧ L ≤ H ∧ 0 < L ∧
    (∏ i, lengths i) ≤ L ^ Fintype.card ι ∧
    Real.log ((L : ℝ) ^ Fintype.card ι) ≤
      (Fintype.card ι : ℝ) * Real.log (H : ℝ) := by
  classical
  let L := Finset.univ.sup lengths
  have hle : ∀ i, lengths i ≤ L :=
    fun i => Finset.le_sup (f := lengths) (Finset.mem_univ i)
  have hLH : L ≤ H := Finset.sup_le fun i _ => hbound i
  have hL : 0 < L := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hpos i) (hle i)
  refine ⟨hle, hLH, hL, ?_, ?_⟩
  · calc
      (∏ i, lengths i) ≤ ∏ _i : ι, L :=
        Finset.prod_le_prod (fun i _ => hle i)
      _ = L ^ Fintype.card ι := by simp
  · rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hL) (by exact_mod_cast hLH))
      (Nat.cast_nonneg _)
end Q484.Tensor
