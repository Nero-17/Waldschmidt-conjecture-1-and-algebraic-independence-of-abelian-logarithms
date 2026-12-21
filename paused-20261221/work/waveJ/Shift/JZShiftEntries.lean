import JKDenHeight

namespace Q484.Main
open Finset

/-- A common local bound for all entries costs at most the sum of their heights. -/
theorem shift_entry_envelope {K W I : Type} [Field K] [Fintype W] [Fintype I]
    (ab : W → K →*₀ ℝ) (weight : W → ℝ) (hw : ∀ w, 0 ≤ weight w)
    (M : Matrix I I K) (C : ℝ)
    (hc : ∀ i j, (∑ w, weight w * max 0 (Real.log (ab w (M i j)))) ≤ C) :
    ∃ B : W → ℝ, (∀ w, 1 ≤ B w) ∧ (∀ w i j, ab w (M i j) ≤ B w) ∧
      (∑ w, weight w * Real.log (B w)) ≤ (Fintype.card I : ℝ)^2 * C := by
  classical
  let cost := fun (w : W) (i j : I) => max 0 (Real.log (ab w (M i j)))
  have hp (w : W) (i j : I) : 0 ≤ cost w i j := le_max_left _ _
  refine ⟨fun w => Real.exp (∑ i, ∑ j, cost w i j), ?_, ?_, ?_⟩
  · intro w
    exact Real.one_le_exp_iff.mpr (sum_nonneg fun i _ => sum_nonneg fun j _ => hp w i j)
  · intro w i j
    by_cases h : 0 < ab w (M i j)
    · apply (Real.log_le_iff_le_exp h).mp
      calc
        _ ≤ cost w i j := le_max_right _ _
        _ ≤ ∑ k, cost w i k := single_le_sum (fun k _ => hp w i k) (mem_univ j)
        _ ≤ ∑ l, ∑ k, cost w l k :=
          single_le_sum (fun l _ => sum_nonneg fun k _ => hp w l k) (mem_univ i)
    · exact (le_of_not_gt h).trans (Real.exp_pos _).le
  · simp only [Real.log_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, C := by
        refine sum_le_sum fun i _ => ?_
        rw [Finset.sum_comm]
        exact sum_le_sum fun j _ => hc i j
      _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

end Q484.Main
