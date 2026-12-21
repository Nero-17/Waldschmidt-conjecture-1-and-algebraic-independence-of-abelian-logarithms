import Mathlib

namespace Q484.JointCrystal
open Matrix
theorem manyPairAtlasCorr {X F : Type} [Fintype X] [DecidableEq X] [Field F]
    (corr : Matrix X X F) {R : ℝ} (hr : 0 < R)
    (ht : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(0:ℝ))) : corr = 1 := by
  rw [mul_zero,mul_zero] at ht
  have hz : ((1-corr).rank:ℝ) ≤ 0 := nonpos_of_mul_nonpos_left ht (by positivity)
  have he : (1-corr).rank = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hz)
  have hb : LinearMap.range (Matrix.toLin' (1-corr)) = ⊥ :=
    Submodule.finrank_eq_zero.mp he
  have hzero := LinearMap.range_eq_bot.mp hb
  exact (sub_eq_zero.mp (Matrix.toLin'.injective (hzero.trans (map_zero _).symm))).symm

#print axioms manyPairAtlasCorr
end Q484.JointCrystal
