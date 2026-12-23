import JMapBridgeN6ChartRadialMajorant

namespace Q484.PackSeven
open MvPolynomial

variable {σ : Type*} [Fintype σ]

theorem n6RadialMassDegree (P : MvPolynomial σ ℂ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (r : ℝ) (hr : 0 ≤ r) :
    n6RadialMass P r ≤ (∑ e ∈ P.support, ‖P.coeff e‖) * (max 1 r)^D := by
  classical
  rw [n6RadialMass, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have sum : (∑ i ∈ e.support, e i) = ∑ i, e i := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    exact not_ne_iff.mp (fun h => hi (Finsupp.mem_support_iff.mpr h))
  have deg : (∑ i, e i) ≤ D := by
    rw [← sum]
    exact (le_totalDegree he).trans hD
  exact (pow_le_pow_left₀ hr (le_max_right 1 r) _).trans
    (pow_le_pow_right₀ (le_max_left 1 r) deg)

theorem n6RadialMassCard (P : MvPolynomial σ ℂ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hN : P.support.card ≤ N) (coeff : ∀ e ∈ P.support, ‖P.coeff e‖ ≤ B) :
    n6RadialMass P r ≤ (N : ℝ) * B * (max 1 r)^D := by
  refine (n6RadialMassDegree P D hD r hr).trans (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (hr.trans (le_max_right 1 r)) D))
  calc
    (∑ e ∈ P.support, ‖P.coeff e‖) ≤ ∑ _e ∈ P.support, B := Finset.sum_le_sum coeff
    _ ≤ (N : ℝ) * B := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hB

/- N6Jet, TeX 868. At n6FactoredJetOperator apply n6RadialMassChart to
each W r l to discharge hW. Apply n6RadialMassCard at radius R^w to Z r
and Y r, add the two bounds and compare with (H j : ℝ) * Real.log 2 for
hZYmass. The parent supplies the actual degree, support and coefficient
bounds and the numerical comparisons at this same level and radius. -/
theorem n6RadialMassChart (P : MvPolynomial σ ℂ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (rad : ℝ) (hr : 0 ≤ rad) (h1 : rad ≤ 1) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hN : P.support.card ≤ N) (coeff : ∀ e ∈ P.support, ‖P.coeff e‖ ≤ B) :
    n6RadialMass P rad ≤ (N : ℝ) * B := by
  simpa only [max_eq_left h1,one_pow,mul_one] using
    n6RadialMassCard P D hD rad hr N B hB hN coeff

#print axioms n6RadialMassDegree
#print axioms n6RadialMassCard
#print axioms n6RadialMassChart
end Q484.PackSeven
