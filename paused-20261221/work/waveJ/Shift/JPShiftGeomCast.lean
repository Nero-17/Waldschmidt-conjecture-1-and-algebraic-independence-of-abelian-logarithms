import Mathlib
namespace Q484.Main
theorem shift_geom_cast (F C L g P N : ℕ) (hp : P ≤ L ^ 2)
    (h : ((F : ℝ) * C * (L : ℝ) ^ (g + 1) + (L : ℝ) ^ 2) * 3 < (N : ℝ) ^ 2) :
    (F * L.choose (g + 1) * C + P) * 3 < N ^ 2 := by
  have hc : L.choose (g + 1) ≤ L ^ (g + 1) := Nat.choose_le_pow L (g + 1)
  have hn : (F * C * L ^ (g + 1) + L ^ 2) * 3 < N ^ 2 := by exact_mod_cast h
  refine lt_of_le_of_lt (Nat.mul_le_mul_right 3 (Nat.add_le_add ?_ hp)) hn
  rw [Nat.mul_right_comm F (L.choose (g + 1)) C]
  exact Nat.mul_le_mul_left _ hc
end Q484.Main
#print axioms Q484.Main.shift_geom_cast
