import Q484.HeightGrid.HExp

namespace Q484.HeightDisk
open PowerSeries

variable {K : Type*} [NormedField K]

/-- The long Weierstrass coordinate t²x, evaluated at t = q T(q). -/
noncomputable def longSeries (A T : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => ∑ i ∈ Finset.range (n+1), coeff i A * coeff (n-i) (T^i)

theorem longSeries_subst (A T : PowerSeries K) :
    longSeries A T = PowerSeries.subst (X * T) A := by
  have h : constantCoeff (X * T) = 0 := by simp
  ext n
  rw [longSeries, coeff_mk, coeff_subst' (HasSubst.of_constantCoeff_zero' h)]
  trans ∑ i ∈ Finset.range (n+1), coeff i A • coeff n ((X * T)^i)
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp [mul_pow, coeff_X_pow_mul', hi', smul_eq_mul]
  · symm
    apply finsum_eq_sum_of_support_subset
    intro i hi
    change i ∈ Finset.range (n+1)
    by_contra hn
    have hi' : ¬ i ≤ n := fun hil => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hil))
    apply hi
    simp [mul_pow, coeff_X_pow_mul', hi']

theorem longSeries_zero (A T : PowerSeries K) :
    coeff 0 (longSeries A T) = coeff 0 A := by
  simp [longSeries]

theorem longSeries_one (A T : PowerSeries K) (hT : coeff 0 T = 1) :
    coeff 1 (longSeries A T) = coeff 1 A := by
  rw [longSeries, coeff_mk, Finset.sum_range_succ]
  simp [coeff_one, hT]

theorem longSeries_bound [IsUltrametricDist K] (A T : PowerSeries K) (p : ℝ)
    (hp : 1 ≤ p) (hA : ∀ n, ‖coeff n A‖ ≤ 1)
    (hT : ∀ n, ‖coeff n T‖ ≤ p^n) (n : ℕ) :
    ‖coeff n (longSeries A T)‖ ≤ p^n := by
  have hp₀ := zero_le_one.trans hp
  rw [longSeries, coeff_mk]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hp₀ n)
  intro i _
  rw [norm_mul]
  refine (mul_le_mul (hA i) (Q484.HeightGrid.hSeries_pow_bound hT hp₀ i (n-i))
    (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact pow_le_pow_right₀ hp (Nat.sub_le n i)

#print axioms longSeries_subst
#print axioms longSeries_zero
#print axioms longSeries_one
#print axioms longSeries_bound
end Q484.HeightDisk
