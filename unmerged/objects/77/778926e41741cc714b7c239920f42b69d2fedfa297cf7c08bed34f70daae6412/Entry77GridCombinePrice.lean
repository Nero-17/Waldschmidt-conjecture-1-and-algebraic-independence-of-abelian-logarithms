import Q484.Katz.Entry77GridPrecision
namespace Q484.Katz
set_option maxHeartbeats 1200000

theorem entry77GridCombinePrice {Cd Ca height den arch : ℝ} {bits H D J z B : ℕ}
    (hd : 0 ≤ Cd) (ha : 0 ≤ Ca) (hh : 0 ≤ height) (hz : 0 < z) (hb : 1 ≤ B)
    (denBound : den ≤ Cd*(1+(bits:ℝ)+H+D+J)*(1+Real.log (2+(H:ℝ)+D+J)+Real.log z))
    (archBound : arch ≤ Ca*(1+height+H+D+J)*(1+Real.log (2+(H:ℝ)+D+J)+Real.log B)) :
    den + arch ≤ (Cd+Ca)*(1+(bits:ℝ)+height+H+D+J)*
      (1+Real.log (2+(H:ℝ)+D+J)+Real.log z+Real.log B) := by
  have lz : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast hz)
  have lb : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hb)
  have ll : 0 ≤ Real.log (2+(H:ℝ)+D+J) := Real.log_nonneg (by
    linarith [Nat.cast_nonneg (α:=ℝ) H,Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) J])
  rw [add_mul Cd Ca,add_mul]
  refine add_le_add (denBound.trans ?_) (archBound.trans ?_)
  · apply mul_le_mul _ (le_add_of_nonneg_right lb) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hd
  · apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) bits]) ha

#print axioms entry77GridCombinePrice
end Q484.Katz
