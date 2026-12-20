import Q484.HeightComplex.ChartGrowth

namespace Q484.HeightFull
open Filter Topology Q484.HeightComplex
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
set_option maxHeartbeats 800000

theorem markedArchVec (expV : ℂ × ℂ →+ G) (u : ℂ →+ H)
    (sectionV : H → G) (inc : ℂ →+ G) (ζ : ℂ → ℂ)
    (ch : ∀ a b, u a ≠ 0 → expV (a,b + ζ a) = sectionV (u a) + inc b)
    (L : ℂ →L[ℝ] ℂ) (period : ∀ a b, expV (a,b) = 0 → b = L a)
    (Z T : ℂ) {N r : ℕ} (hn : 0 < N) (hr : r ≤ N) {z v : ℂ} (hz : u z ≠ 0)
    (h : N • (sectionV (u z) + inc v) = r • expV (Z,T)) :
    ‖v‖ ≤ ‖T - L Z‖ + ‖L z‖ + ‖ζ z‖ := by
  have he : expV (N • z - r • Z,N • (v + ζ z) - r • T) = 0 := by
    change expV (N • (z,v + ζ z) - r • (Z,T)) = 0
    rw [map_sub,map_nsmul,map_nsmul,ch _ _ hz,h,sub_self]
  have heq := period _ _ he
  rw [map_sub,map_nsmul,map_nsmul] at heq
  have hid : N • (v + ζ z - L z) = r • (T - L Z) := by
    rw [smul_sub, smul_sub]
    linear_combination (norm := abel) heq
  have hb : ‖v + ζ z - L z‖ ≤ ‖T - L Z‖ := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast hn)
    have hnorm (n : ℕ) (x : ℂ) : ‖n • x‖ = (n:ℝ) * ‖x‖ := by rw [nsmul_eq_mul,norm_mul,Complex.norm_natCast]
    rw [← hnorm, hid, hnorm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (norm_nonneg _)
  calc
    _ = ‖(v + ζ z - L z) + L z - ζ z‖ := by rw [sub_add_cancel,add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left_or_right_aux hb)
  where
    add_le_add_left_or_right_aux {a b c d : ℂ} (h : ‖a‖ ≤ ‖b‖) :
        ‖a + c‖ + ‖d‖ ≤ ‖b‖ + ‖c‖ + ‖d‖ :=
      add_le_add ((norm_add_le _ _).trans (add_le_add h le_rfl)) le_rfl

#print axioms markedArchVec
end Q484.HeightFull

