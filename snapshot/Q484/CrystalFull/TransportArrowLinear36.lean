import Mathlib

namespace Q484.CrystalFull
open Matrix
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The input is the linear return map, after the coefficient twist has expired. -/
theorem transportArrowLinear36 (F L C : Matrix ι ι K) (hL : IsUnit L)
    (h : F * L = L * C) (n : ℕ) :
    C ^ n * L⁻¹ = L⁻¹ * F ^ n := by
  have hd := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have step : C * L⁻¹ = L⁻¹ * F := by
    calc
      C * L⁻¹ = L⁻¹ * (L * C) * L⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul L hd, one_mul]
      _ = L⁻¹ * F := by
        rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv L hd, mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, step, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, ← pow_succ]

theorem transportArrowLinearRow36 (F L C : Matrix ι ι K) (hL : IsUnit L)
    (h : F * L = L * C) (x : ι → K) (a : K) (hx : x ᵥ* C = a • x) (n : ℕ) :
    (x ᵥ* L⁻¹) ᵥ* (F ^ n) = a ^ n • (x ᵥ* L⁻¹) := by
  have hp : x ᵥ* (C ^ n) = a ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hx, smul_smul, ← pow_succ]
  rw [vecMul_vecMul, ← transportArrowLinear36 F L C hL h n,
    ← vecMul_vecMul, hp, smul_vecMul]

#print axioms transportArrowLinear36
#print axioms transportArrowLinearRow36
end Q484.CrystalFull
