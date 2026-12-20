import Q484.Local.Factorial

namespace Q484.HeightDisk
open PowerSeries
noncomputable section

variable {K : Type*} [NormedField K]

/-- The normalized double primitive of (1-F)/X² for F = X² ℘(X). -/
def sigmaLog (F : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => if n < 2 then 0 else
    -coeff n F / ((n : K) * ((n - 1 : ℕ) : K))

theorem sigmaLog_constantCoeff (F : PowerSeries K) :
    constantCoeff (sigmaLog F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, sigmaLog, coeff_mk, ite_eq_left (by decide)]

theorem sigmaLog_linear (F : PowerSeries K) : coeff 1 (sigmaLog F) = 0 := by
  rw [sigmaLog, coeff_mk, ite_eq_left (by decide)]

theorem sigmaLog_coeff (F : PowerSeries K) (n : ℕ) :
    coeff (n+2) (sigmaLog F) =
      -coeff (n+2) F / (((n+2 : ℕ) : K) * ((n+1 : ℕ) : K)) := by
  rw [sigmaLog, coeff_mk, ite_eq_right (by omega), show n+2-1=n+1 by omega]

variable [CharZero K]

theorem sigmaLog_eq (F : PowerSeries K) (h0 : coeff 0 F = 1) (h1 : coeff 1 F = 0) :
    X ^ 2 * derivative (derivative (sigmaLog F)) = 1 - F := by
  ext n
  rw [sq, mul_assoc, map_sub]
  match n with
  | 0 => rw [h0]; simp [coeff_zero_eq_constantCoeff]
  | 1 => rw [coeff_succ_X_mul, h1]; simp
  | n+2 =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
      sigmaLog_coeff, mul_assoc]
    have hn : ((n+2 : ℕ) : K) * ((n+1 : ℕ) : K) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    rw [← Nat.cast_add_one (n+1), ← Nat.cast_add_one n]
    rw [div_mul_cancel₀ _ hn]
    simp

theorem sigmaLog_bound (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] (F : PowerSeries K)
    (hF : ∀ n, ‖coeff n F‖ ≤ (p : ℝ)^n) (n : ℕ) :
    ‖coeff n (sigmaLog F)‖ ≤ ((p : ℝ)^2)^n := by
  match n with
  | 0 => simp [coeff_zero_eq_constantCoeff, sigmaLog_constantCoeff]
  | 1 => rw [sigmaLog_linear, norm_zero]; positivity
  | n+2 =>
    have he : (((n+2 : ℕ) : K) * ((n+1 : ℕ) : K))⁻¹ =
        (n.factorial : K) * ((n+2).factorial : K)⁻¹ := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
        ← mul_assoc, mul_inv_rev _ (n.factorial : K), ← mul_assoc, mul_inv_cancel₀
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
    rw [sigmaLog_coeff, div_eq_mul_inv, he, norm_mul, norm_neg, norm_mul, sq, mul_pow]
    exact mul_le_mul (hF _) ((mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans
        (Q484.Local.local_inverse_factorial_le p K _)) (by positivity) (by positivity)

end
end Q484.HeightDisk

#print axioms Q484.HeightDisk.sigmaLog_eq
#print axioms Q484.HeightDisk.sigmaLog_bound
#print axioms Q484.HeightDisk.sigmaLog_constantCoeff
#print axioms Q484.HeightDisk.sigmaLog_linear
