import Q484.HeightFull.MarkedUnitRatioLocal

namespace Q484.Height.MarkedUnit
open Real
variable {L : Type} [NormedField L] {r : L} {B D : ℝ}

theorem scaleLossArch (hB : 1 ≤ B) (hr : ‖r⁻¹‖ ≤ B) :
    max ((max (2*(100*B)) (2*sqrt (3*(100*B))/‖r‖))^3) 1 *
      (4*sqrt (3*(100*B))) ≤ (600^3*1200)*B^7 := by
  rw [norm_inv] at hr
  have h : 0 ≤ B := by linarith
  have hs : sqrt (3*(100*B)) ≤ 300*B := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [mul_nonneg h (sub_nonneg.mpr hB)]
  have hm : max (2*(100*B)) (2*sqrt (3*(100*B))/‖r‖) ≤ 600*B^2 := by
    refine max_le (by nlinarith [mul_nonneg h (sub_nonneg.mpr hB)]) ?_
    rw [div_eq_mul_inv]
    calc
      _ ≤ 2*(300*B)*B := by gcongr
      _ = _ := by ring
  have hc : max ((max (2*(100*B)) (2*sqrt (3*(100*B))/‖r‖))^3) 1 ≤ (600*B^2)^3 := by
    exact max_le (pow_le_pow_left₀ (by positivity) hm _) (one_le_pow₀ (by nlinarith))
  calc
    _ ≤ (600*B^2)^3 * (4*(300*B)) := mul_le_mul hc (by gcongr) (by positivity) (by positivity)
    _ = _ := by ring

theorem scaleLossUltra (hB : 1 ≤ B) (hr : ‖r⁻¹‖ ≤ B) :
    max ((max B (sqrt B/‖r‖))^3) 1 * sqrt B ≤ B^7 := by
  rw [norm_inv] at hr
  have h : 0 ≤ B := by linarith
  have hs : sqrt B ≤ B := (Real.sqrt_le_iff).mpr ⟨h,by nlinarith⟩
  have hm : max B (sqrt B/‖r‖) ≤ B^2 := by
    rw [div_eq_mul_inv, sq]
    exact max_le (by nlinarith) (mul_le_mul hs hr (by positivity) h)
  have hc : max ((max B (sqrt B/‖r‖))^3) 1 ≤ (B^2)^3 :=
    max_le (pow_le_pow_left₀ (by positivity) hm _) (one_le_pow₀ (one_le_pow₀ hB))
  calc
    _ ≤ (B^2)^3 * B := mul_le_mul hc hs (by positivity) (by positivity)
    _ = _ := by ring

theorem scaleLossArchExp (hD : 0 ≤ D) (hr : ‖r⁻¹‖ ≤ exp D) :
    max ((max (2*(100*exp D)) (2*sqrt (3*(100*exp D))/‖r‖))^3) 1 *
      (4*sqrt (3*(100*exp D))) ≤ exp (log (600^3*1200) + 7*D) := by
  rw [exp_add, exp_log (by norm_num : (0:ℝ) < 600^3*1200),
    show (7:ℝ)*D = (7:ℕ)*D by norm_num, exp_nat_mul]
  exact scaleLossArch (one_le_exp_iff.mpr hD) hr

theorem scaleLossUltraExp (hD : 0 ≤ D) (hr : ‖r⁻¹‖ ≤ exp D) :
    max ((max (exp D) (sqrt (exp D)/‖r‖))^3) 1 * sqrt (exp D) ≤ exp (7*D) := by
  rw [show (7:ℝ)*D = (7:ℕ)*D by norm_num, exp_nat_mul]
  exact scaleLossUltra (one_le_exp_iff.mpr hD) hr

theorem scaleLossArchLog (hD : 0 ≤ D) (hr : ‖r⁻¹‖ ≤ exp D) :
    log (max ((max (2*(100*exp D)) (2*sqrt (3*(100*exp D))/‖r‖))^3) 1 *
      (4*sqrt (3*(100*exp D)))) ≤ log (600^3*1200) + 7*D :=
  (Real.log_le_iff_le_exp (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (by positivity))).mpr (scaleLossArchExp hD hr)

theorem scaleLossUltraLog (hD : 0 ≤ D) (hr : ‖r⁻¹‖ ≤ exp D) :
    log (max ((max (exp D) (sqrt (exp D)/‖r‖))^3) 1 * sqrt (exp D)) ≤ 7*D :=
  (Real.log_le_iff_le_exp (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (by positivity))).mpr (scaleLossUltraExp hD hr)

#print axioms scaleLossArchLog
#print axioms scaleLossUltraLog
#print axioms scaleLossArchExp
#print axioms scaleLossUltraExp
end Q484.Height.MarkedUnit

