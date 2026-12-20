import Mathlib

namespace Q484.Signed.Direct

theorem psiRawTailPrice {K : Type*} [Norm K] (a : K) (p : ℕ) [Fact p.Prime]
    (D E J bits n : ℕ) (A H B G L recv : ℝ)
    (hcoeff : ‖a‖ ≤ (2:ℝ)^bits * Real.exp (A*D+H*n))
    (hrecv : bits*Real.log 2 + (A+B)*D + J*(G+2*B+Real.log p) ≤ recv*Real.log 2)
    (hslope : H+E*B ≤ L*Real.log p) :
    ‖a‖ * ((p:ℝ)^(-L))^n * Real.exp (((D+E*n:ℕ):ℝ)*B + J*(G+2*B+Real.log p)) ≤
      (2:ℝ)^recv := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff
    (show 0 ≤ ((p:ℝ)^(-L))^n by positivity)) (Real.exp_pos _).le).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_exp,Real.log_pow,Real.log_rpow hp,
    Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  push_cast
  linarith only [hrecv,mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg n)]

theorem psiRawTailPrice_nat {K : Type*} [Norm K] (a : K) (p : ℕ) [Fact p.Prime]
    (D E J bits n : ℕ) (A H B G : ℝ) (L : ℕ) (recv : ℝ)
    (hcoeff : ‖a‖ ≤ (2:ℝ)^bits * Real.exp (A*D+H*n))
    (hrecv : bits*Real.log 2 + (A+B)*D + J*(G+2*B+Real.log p) ≤ recv*Real.log 2)
    (hslope : H+E*B ≤ L*Real.log p) :
    ‖a‖ * ((p:ℝ)^L)⁻¹^n * Real.exp (((D+E*n:ℕ):ℝ)*B + J*(G+2*B+Real.log p)) ≤
      (2:ℝ)^recv := by
  simpa only [Real.rpow_neg (Nat.cast_nonneg p),Real.rpow_natCast] using
    psiRawTailPrice a p D E J bits n A H B G L recv hcoeff hrecv hslope

#print axioms psiRawTailPrice
#print axioms psiRawTailPrice_nat
end Q484.Signed.Direct
