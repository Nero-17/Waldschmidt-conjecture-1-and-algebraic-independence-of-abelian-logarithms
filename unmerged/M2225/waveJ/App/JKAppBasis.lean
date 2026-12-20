import Mathlib

namespace Q484.Unnumbered20
open Finset Real

/-- The free-scale argument, for any chosen longest basis vector. -/
theorem longest_basis_log_budget {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (i : ι) (hb : ∀ j, 1 ≤ b j)
    (C V : ℝ) (hcov : (∏ j, b j) ≤ C * V) :
    b i ≤ C * V ∧
    log (b i ^ Fintype.card ι) - log (∏ j, b j) ≤
      ((Fintype.card ι : ℝ) - 1) * log (C * V) := by
  have hi : i ∈ (univ : Finset ι) := mem_univ i
  have hrest : 1 ≤ ∏ j ∈ univ.erase i, b j := by
    suffices h : ∀ s : Finset ι, 1 ≤ ∏ j ∈ s, b j from h _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hb a) ih
  have hp : 0 < b i := zero_lt_one.trans_le (hb i)
  have hprod : b i ≤ ∏ j, b j := by
    calc
      b i ≤ b i * ∏ j ∈ univ.erase i, b j :=
        le_mul_of_one_le_right hp.le hrest
      _ = ∏ j, b j := Finset.mul_prod_erase _ b hi
  have hdim : 1 ≤ (Fintype.card ι : ℝ) := by
    letI : Nonempty ι := ⟨i⟩
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_pos (α := ι)).ne'
  refine ⟨hprod.trans hcov, ?_⟩
  rw [Real.log_pow]
  have hh := Real.log_le_log hp hprod
  have hc := Real.log_le_log hp (hprod.trans hcov)
  nlinarith [mul_nonneg (sub_nonneg.mpr hdim) (sub_nonneg.mpr hc)]

end Q484.Unnumbered20
