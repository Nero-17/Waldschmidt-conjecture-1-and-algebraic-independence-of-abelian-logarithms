import JTGeoBinary
open NumberField Module
namespace Q484.Refs25
theorem JUGeo_uniform_log (K : Type) [Field K] [NumberField K] (Q : ℝ) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log ((2 : ℝ) ^ (-Q))) =
      -Q * Real.log 2 := by
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    div_self hn, one_mul, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
end Q484.Refs25
