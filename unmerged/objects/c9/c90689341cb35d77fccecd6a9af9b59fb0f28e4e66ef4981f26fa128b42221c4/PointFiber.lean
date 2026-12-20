import Q484.HeightDisk.LongPoint
import Q484.HeightDisk.FlowIsometry
import Q484.HeightDisk.ShortNeg

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1500000

theorem pointFiber (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q r : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hr : ‖r‖ ≤ ((p:ℝ)^6)⁻¹)
    (hqn : q ≠ 0) (hrn : r ≠ 0) (hx : longPointX E W T q = longPointX E W T r) :
    r = q ∨ r = -q := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hu := (modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow).2.2.1
  have inj (z : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (hzn : z ≠ 0)
      (ex : longPointX E W T z = longPointX E W T r)
      (ey : longPointY E W T z = longPointY E W T r) : r = z := by
    have hi := flowIsometry hp1 hu hr hz
    have tr := (longPoint p E W T h1 h2 h3 h4 h6 hw hflow r hr hrn).2.2.2.2.1
    have tz := (longPoint p E W T h1 h2 h3 h4 h6 hw hflow z hz hzn).2.2.2.2.1
    rw [tr,tz,ex,ey,sub_self,norm_zero] at hi
    exact sub_eq_zero.mp (norm_eq_zero.mp hi.symm)
  have eq := (longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hqn).1
  have er := (longPoint p E W T h1 h2 h3 h4 h6 hw hflow r hr hrn).1
  rw [hx] at eq
  have hf : (longPointY E W T q - longPointY E W T r) *
      (longPointY E W T q + longPointY E W T r + E.a₁ * longPointX E W T r + E.a₃) = 0 := by
    linear_combination eq - er
  rcases mul_eq_zero.mp hf with e|e
  · exact Or.inl (inj q hq hqn hx (sub_eq_zero.mp e))
  obtain ⟨ex,ey⟩ := shortNeg E W T hw hflow q
  have ex' : longPointX E W T (-q) = longPointX E W T r := by
    rw [← hx]
    exact congrArg (fun z : K => z - E.b₂/12) ex
  refine Or.inr (inj (-q) (by rwa [norm_neg]) (neg_ne_zero.mpr hqn) ex' ?_)
  unfold longPointY at e ⊢
  rw [ex', ey]
  rw [hx] at e
  linear_combination -e

#print axioms pointFiber
end Q484.HeightDisk
