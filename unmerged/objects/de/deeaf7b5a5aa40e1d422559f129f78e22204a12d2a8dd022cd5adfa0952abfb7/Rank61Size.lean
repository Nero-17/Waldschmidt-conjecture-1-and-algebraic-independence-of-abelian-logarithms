import Mathlib
namespace Q484.HeightFull
/-- A grid of polynomial size with an exponent bounded independently of the stage. -/
theorem rank61Size {m L e D : ℕ} (hm : 0 < m) (he : e ≤ D) (hL : L ≤ m ^ e) :
    L ≤ m ^ D :=
  hL.trans (Nat.pow_le_pow_right hm he)
#print axioms rank61Size
end Q484.HeightFull
