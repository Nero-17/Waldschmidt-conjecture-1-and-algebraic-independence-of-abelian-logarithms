import Q484.HeightGrid.HExp
import Q484.HeightGrid.HJet

namespace Q484.HeightDisk

open PowerSeries Q484.HeightGrid

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]
  [CharZero K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]

/-- The factorial loss in exponentiating a zero-constant series is at most p per degree. -/
theorem sigmaExp_bound (S : PowerSeries K) (A : ℝ) (hA : 1 ≤ A)
    (h0 : constantCoeff S = 0) (hS : ∀ n : ℕ, ‖coeff n S‖ ≤ A ^ n) :
    constantCoeff (hExpSeries S) = 1 ∧
    ∀ n : ℕ, ‖coeff n (hExpSeries S)‖ ≤ (A * (p : ℝ)) ^ n := by
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans_le hp1
  refine ⟨hExpSeries_constant h0, fun n => ?_⟩
  simpa only [div_inv_eq_mul] using
    hExpSeries_bound h0 hS (zero_le_one.trans hA) (inv_pos.mpr hp0)
      (inv_le_one_of_one_le₀ hp1) (hJet_factorial p K) n

/-- Apply the exponential estimate to the double integral defining log(σ/q). -/
theorem sigmaExp_cube (S : PowerSeries K) (h0 : constantCoeff S = 0)
    (hS : ∀ n : ℕ, ‖coeff n S‖ ≤ ((p : ℝ) ^ 2) ^ n) :
    constantCoeff (hExpSeries S) = 1 ∧
    ∀ n : ℕ, ‖coeff n (hExpSeries S)‖ ≤ ((p : ℝ) ^ 3) ^ n := by
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  rw [show (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * p from pow_succ _ 2]
  exact sigmaExp_bound p S _ (one_le_pow₀ hp1) h0 hS

end Q484.HeightDisk
