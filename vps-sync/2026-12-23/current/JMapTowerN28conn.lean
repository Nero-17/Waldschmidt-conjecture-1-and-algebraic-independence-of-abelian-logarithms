import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Q484.Height.LegendreConnection

variable {F : Type*} [Field F] [CharZero F] {x y t : F}

/-- Relative differential in units of ω = dx/(2y). -/
theorem exactForm (δ : Derivation ℚ F F)
    (curve : y ^ 2 = x * (x - 1) * (x - t))
    (hy : y ≠ 0) (hx : x - t ≠ 0) (dx : δ x = 2*y) (dt : δ t = 0) :
    δ (y / (x - t)) = x - t - t * (t - 1) / (x - t) := by
  have h := congrArg (fun z => δ z) curve
  simp only [pow_two, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero,
    smul_eq_mul, dx, dt] at h
  have dy : δ y = (2*x-1)*(x-t) + x*(x-1) := by
    apply mul_left_cancel₀ (show (2:F)*y ≠ 0 from mul_ne_zero (by norm_num) hy)
    linear_combination h
  rw [δ.leibniz_div]
  simp only [smul_eq_mul, map_sub, dy, dx, dt]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hx), one_mul]
  have cancel : (x-t)^2 * (t*(t-1)/(x-t)) = (x-t)*(t*(t-1)) := by field_simp <;> ring
  rw [mul_sub ((x-t)^2), cancel]
  linear_combination -2 * curve

/-- The lift fixing x acts on coefficients of ω by a ↦ D a - a D y/y. -/
theorem logarithmic (D : Derivation ℚ F F)
    (curve : y ^ 2 = x * (x - 1) * (x - t))
    (hy : y ≠ 0) (hx : x - t ≠ 0) (dx : D x = 0)
    (dt : D t = 2*t*(t-1)) :
    D y / y = -(t*(t-1)/(x-t)) := by
  have h := congrArg (fun z => D z) curve
  simp only [pow_two, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero,
    smul_eq_mul, dx, dt] at h
  rw [← neg_div, div_eq_div_iff hy hx]
  apply mul_left_cancel₀ (show (2:F)*y ≠ 0 from mul_ne_zero (by norm_num) hy)
  linear_combination (x-t) * h + 2*t*(t-1) * curve

/-- Pass to classes, using only annihilation of exact forms and the
compatibility of the induced connection with representatives. -/
theorem derivatives {H : Type*} [AddCommGroup H] (q : F →+ H) (nabla : H → H)
    (δ D : Derivation ℚ F F) (curve : y ^ 2 = x * (x - 1) * (x - t))
    (hy : y ≠ 0) (hx : x - t ≠ 0) (dx : δ x = 2*y) (dt : δ t = 0)
    (Dx : D x = 0) (Dt : D t = 2*t*(t-1))
    (exact_zero : ∀ a, q (δ a) = 0)
    (compat : ∀ a, nabla (q a) = q (D a - a * (D y / y))) :
    nabla (q 1) = q (x-t) ∧ nabla (nabla (q 1)) = q (-(t*(t-1))) := by
  have logy := logarithmic D curve hy hx Dx Dt
  have h := exact_zero (y/(x-t))
  rw [exactForm δ curve hy hx dx dt, map_sub, sub_eq_zero] at h
  have first : nabla (q 1) = q (x-t) := by
    rw [compat, D.map_one_eq_zero, logy, one_mul, zero_sub, neg_neg, ← h]
  refine ⟨first, ?_⟩
  rw [first, compat, map_sub D, Dx, Dt, logy]
  congr 1
  field_simp
  <;> ring

theorem halfNormalization {H : Type*} [AddCommGroup H] [Module ℚ H]
    (N : H →ₗ[ℚ] H) (w v : H) (h : N (N w) = v) :
    ( (1/2 : ℚ) • N ) (((1/2 : ℚ) • N) w) = (1/4 : ℚ) • v := by
  simp only [LinearMap.smul_apply, map_smul, h, smul_smul]
  norm_num

end Q484.Height.LegendreConnection
