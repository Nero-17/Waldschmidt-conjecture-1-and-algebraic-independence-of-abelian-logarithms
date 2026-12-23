import Q484.HeightDisk.ZetaSeries
import Q484.HeightDisk.SigmaExp

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid

theorem u13_sigma {K : Type*} [NormedField K] [CharZero K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    (F : PowerSeries K) (h0 : coeff 0 F = 1) (h1 : coeff 1 F = 0)
    (hb : ∀ n, ‖coeff n F‖ ≤ (p : ℝ)^n) :
    constantCoeff (sigmaLog F) = 0 ∧ coeff 1 (sigmaLog F) = 0 ∧
    X * derivative (sigmaLog F) = zetaSeries F - 1 ∧
    X ^ 2 * derivative (derivative (sigmaLog F)) = 1 - F ∧
    coeff 1 (X * hExpSeries (sigmaLog F)) = 1 ∧
    ∀ n, ‖coeff n (hExpSeries (sigmaLog F))‖ ≤ ((p : ℝ)^3)^n := by
  obtain ⟨he,hb'⟩ := sigmaExp_cube p (sigmaLog F) (sigmaLog_constantCoeff F)
    (sigmaLog_bound p F hb)
  refine ⟨sigmaLog_constantCoeff F,sigmaLog_linear F,?_,sigmaLog_eq F h0 h1,?_,hb'⟩
  · rw [zetaSeries,add_sub_cancel_left]
  · rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff,he]
end Q484.HeightDisk
