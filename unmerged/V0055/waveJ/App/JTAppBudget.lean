import JTAppTail
namespace Q484.JAppHetero
open Filter
open scoped Topology

theorem strict_tail_base_lt_one {l ε : ℝ}
    (h : 3 * ε < l * Real.log 2) :
    (2 : ℝ) ^ (-l) * (1 + 3 * ε) < 1 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_mul_eq_div]
  apply (div_lt_one (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) l)).2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    1 + 3 * ε < Real.log 2 * l + 1 := by linarith
    _ ≤ Real.exp (Real.log 2 * l) := Real.add_one_le_exp _

theorem strict_tail_tendsto_zero {l ε : ℝ}
    (hε : 0 ≤ ε) (h : 3 * ε < l * Real.log 2) :
    Tendsto (fun n : ℕ =>
      ∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => Finset.sum_nonneg (fun j _ => by positivity))
    (fun n => strict_binomial_tail25 n l ε hε) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity))
    (strict_tail_base_lt_one h)
end Q484.JAppHetero
