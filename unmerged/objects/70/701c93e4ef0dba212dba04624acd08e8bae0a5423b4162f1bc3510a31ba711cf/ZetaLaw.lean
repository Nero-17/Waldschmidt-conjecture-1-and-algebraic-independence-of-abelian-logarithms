import Q484.HeightDisk.ZetaDouble
import Q484.HeightDisk.ZetaNeg

namespace Q484.HeightDisk
open scoped Classical
open PowerSeries WeierstrassCurve.Affine
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1600000

theorem zetaZero (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W)) :
    longL E W T 0 = 0 := by
  have h := zetaNeg E W T hw hflow 0
  rw [neg_zero] at h
  linear_combination h/2

theorem zetaLaw (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q r : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hr : ‖r‖ ≤ ((p:ℝ)^6)⁻¹)
    (hqn : q ≠ 0) (hrn : r ≠ 0) (hsum : q+r ≠ 0) :
    longL E W T (q+r) = longL E W T q + longL E W T r +
      (E.toAffine.slope (longPointX E W T q) (longPointX E W T r)
        (longPointY E W T q) (longPointY E W T r) + E.a₁/2) := by
  by_cases he : q = r
  · subst r
    exact zetaDouble p E W T h1 h2 h3 h4 h6 hw hflow q hq hqn
  have hn : q^2 ≠ r^2 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact he h
    · exact hsum (by rw [h,neg_add_cancel])
  have hx : longPointX E W T q ≠ longPointX E W T r := by
    intro h
    rcases pointFiber p E W T h1 h2 h3 h4 h6 hw hflow q r hq hr hqn hrn h with h|h
    · exact he h.symm
    · exact hsum (by rw [h,add_neg_cancel])
  rw [zetaChord p E W T h1 h2 h3 h4 h6 hw hflow q r hq hr hqn hrn hn,slope_of_X_ne hx]
  unfold longShortY longShortX
  simp only [add_sub_add_right_eq_sub]
  have h := sub_ne_zero.mpr hx
  field_simp
  ring

#print axioms zetaZero
#print axioms zetaLaw
end Q484.HeightDisk

