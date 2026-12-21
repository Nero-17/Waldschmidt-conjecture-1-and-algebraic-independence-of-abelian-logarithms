import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstPeriodOrientation (Λ Λ' : ℤ × ℤ →+ ℂ) (c : ℂ)
    (R : Matrix (Fin 2) (Fin 2) ℤ)
    (period : ∀ x y : ℤ, c * Λ (x,y) =
      Λ' (R 0 0*x + R 0 1*y,R 1 0*x + R 1 1*y))
    (source : 0 < (Λ (1,0)).re * (Λ (0,1)).im - (Λ (1,0)).im * (Λ (0,1)).re)
    (target : 0 < (Λ' (1,0)).re * (Λ' (0,1)).im - (Λ' (1,0)).im * (Λ' (0,1)).re) :
    0 ≤ R.det := by
  have lin (x y : ℤ) : Λ' (x,y) = (x : ℂ) * Λ' (1,0) + (y : ℂ) * Λ' (0,1) := by
    have e : (x,y) = x • ((1,0) : ℤ × ℤ) + y • ((0,1) : ℤ × ℤ) := by ext <;> simp
    rw [e,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  have a := period 1 0
  have b := period 0 1
  simp only [mul_one,mul_zero,zero_add,add_zero] at a b
  rw [lin] at a b
  have h : 0 ≤ (c * Λ (1,0)).re * (c * Λ (0,1)).im -
      (c * Λ (1,0)).im * (c * Λ (0,1)).re := by
    convert mul_nonneg (add_nonneg (sq_nonneg c.re) (sq_nonneg c.im)) source.le using 1
    simp only [Complex.mul_re,Complex.mul_im]
    ring
  rw [a,b] at h
  have hn : 0 ≤ (R.det : ℝ) := by
    apply nonneg_of_mul_nonneg_left _ target
    convert h using 1
    simp [Matrix.det_fin_two,Complex.mul_re,Complex.mul_im]
    <;> ring
  exact_mod_cast hn

#print axioms firstPeriodOrientation
end Q484.Crystal.NeroFirstCopy
