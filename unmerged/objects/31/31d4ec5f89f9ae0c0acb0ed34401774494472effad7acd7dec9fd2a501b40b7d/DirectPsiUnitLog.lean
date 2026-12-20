import Q484.HeightDisk.LongUnits

namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid PowerSeries
variable {F : Type} [NormedField F] [CharZero F]
variable (φ : F →+* ℂ) (P : PowerSeries F) {B : ℝ}
set_option maxHeartbeats 1500000

theorem psiSigmaLog_bound (hB : 0 ≤ B) (hp : ∀ n, ‖φ (coeff n P)‖ ≤ B^n) (n : ℕ) :
    ‖φ (coeff n (sigmaLog P))‖ ≤ B^n := by
  match n with
  | 0 => simp [coeff_zero_eq_constantCoeff, sigmaLog_constantCoeff]
  | 1 => rw [sigmaLog_linear, map_zero, norm_zero, pow_one]; exact hB
  | n+2 =>
    rw [sigmaLog_coeff, map_div₀, map_neg, map_mul, map_natCast, map_natCast,
      norm_div, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]))).trans (hp _)

theorem psiSigmaLog_derivative_bound (hB : 0 ≤ B) (hp : ∀ n, ‖φ (coeff n P)‖ ≤ B^n)
    (n : ℕ) : ‖φ (coeff n (derivative (sigmaLog P)))‖ ≤ B^(n+1) := by
  rw [coeff_derivative]
  cases n with
  | zero => simp [sigmaLog_linear, hB]
  | succ n =>
    rw [sigmaLog_coeff, ← Nat.cast_add_one]
    have he : -coeff (n+2) P / (((n+2:ℕ):F) * ((n+1:ℕ):F)) * ((n+2:ℕ):F) =
        -coeff (n+2) P / ((n+1:ℕ):F) := by
      have hn : ((n+2:ℕ):F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_comm (((n+2:ℕ):F)), ← div_div, div_mul_cancel₀ _ hn]
    rw [he, map_div₀, map_neg, map_natCast, norm_div, norm_neg, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])).trans (hp _)

theorem psiSigmaSeries_zero : constantCoeff (sigmaSeries P) = 1 :=
  hExpSeries_constant (sigmaLog_constantCoeff P)

theorem psiSigmaSeries_bound (hB : 0 ≤ B) (hp : ∀ n, ‖φ (coeff n P)‖ ≤ B^n) (n : ℕ) :
    ‖φ (coeff n (sigmaSeries P))‖ ≤ B^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff,psiSigmaSeries_zero]
    | succ n =>
      have hd : derivative (sigmaSeries P) = sigmaSeries P * derivative (sigmaLog P) :=
        hExpSeries_derivative (sigmaLog_constantCoeff P)
      apply le_of_mul_le_mul_right _ (show 0 < ((n+1:ℕ):ℝ) by positivity)
      rw [← Complex.norm_natCast, ← map_natCast φ, ← norm_mul, ← map_mul, Nat.cast_add_one,
        ← coeff_derivative, hd, coeff_mul, map_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          φ (coeff i (sigmaSeries P) * coeff j (derivative (sigmaLog P))))]
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (b := ∑ _i ∈ Finset.range (n+1), B^(n+1)) (Finset.sum_le_sum ?_) ?_
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [map_mul,norm_mul]
        refine (mul_le_mul (ih i hi') (psiSigmaLog_derivative_bound φ P hB hp (n-i))
          (norm_nonneg _) (pow_nonneg hB _)).trans_eq ?_
        rw [← pow_add, show i + (n-i+1) = n+1 by omega]
      · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul, mul_comm, ← Nat.cast_add_one, map_natCast, Complex.norm_natCast]

#print axioms psiSigmaSeries_bound
#print axioms psiSigmaLog_bound
end Q484.Signed.Direct


