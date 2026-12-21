import Q484.HeightGrid.HChart
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.Signed
noncomputable section
variable {K : Type} [Field K]

theorem hpSeries_inverse_recursion (P : PowerSeries K) (hP : constantCoeff P = 1)
    (n : ℕ) :
    coeff (n+1) P⁻¹ =
      -∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n+1)).erase (0,n+1),
        coeff ij.1 P * coeff ij.2 P⁻¹ := by
  classical
  have hmul : P * P⁻¹ = 1 := by
    rw [mul_comm]
    exact PowerSeries.inv_mul_cancel P (hP.trans_ne one_ne_zero)
  have he := congrArg (coeff (n+1)) hmul
  rw [PowerSeries.coeff_mul] at he
  have hm : (0,n+1) ∈ Finset.HasAntidiagonal.antidiagonal (n+1) := by simp
  rw [← Finset.add_sum_erase _ _ hm] at he
  apply eq_neg_of_add_eq_zero_left
  simpa [coeff_zero_eq_constantCoeff,hP] using he

theorem hpSeries_factor (P Q : PowerSeries K)
    (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1) :
    constantCoeff (P*Q) = 1 ∧ constantCoeff (P*Q)⁻¹ = 1 ∧
      (P*Q)⁻¹ * (P*Q) = 1 ∧
      ∀ n : ℕ, coeff (n+1) (P*Q)⁻¹ =
        -∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n+1)).erase (0,n+1),
          coeff ij.1 (P*Q) * coeff ij.2 (P*Q)⁻¹ := by
  have h : constantCoeff (P*Q) = 1 := by rw [map_mul,hP,hQ,one_mul]
  exact ⟨h, by rw [PowerSeries.constantCoeff_inv,h,inv_one],
    PowerSeries.inv_mul_cancel _ (h.trans_ne one_ne_zero),hpSeries_inverse_recursion _ h⟩

theorem hpSeries_factor_bound {L : Type} [NormedField L] [IsUltrametricDist L]
    (P Q : PowerSeries L) (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1)
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ n, ‖coeff n P‖ ≤ B^n)
    (hq : ∀ n, ‖coeff n Q‖ ≤ B^n) :
    (∀ n, ‖coeff n (P*Q)‖ ≤ B^n) ∧ (∀ n, ‖coeff n (P*Q)⁻¹‖ ≤ B^n) := by
  have hm := hSeries_mul_bound hp hq hB
  exact ⟨hm,hSeries_inv_bound (hpSeries_factor P Q hP hQ).1 hm hB⟩

#print axioms hpSeries_factor
#print axioms hpSeries_factor_bound
end
end Q484.Native1421
