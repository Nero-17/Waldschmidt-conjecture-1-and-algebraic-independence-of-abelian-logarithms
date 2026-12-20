import Q484.HeightDisk.PointGroup
import Q484.HeightDisk.FlowIsometry

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid WeierstrassCurve.Affine
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1200000

theorem longGroupInj (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q r : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hr : ‖r‖ ≤ ((p:ℝ)^6)⁻¹)
    (he : longGroupPoint E W T q = longGroupPoint E W T r) : q = r := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨_,_,ht,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  let param : E.toAffine.Point → K
    | .zero => 0
    | .some x y _ => -x/y
  have recover (z : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) :
      z * hValue T z = param (longGroupPoint E W T z) := by
    by_cases hn : z = 0
    · rw [hn,longGroupPoint_zero,zero_mul]
    have h := longPoint p E W T h1 h2 h3 h4 h6 hw hflow z hz hn
    have eq : E.toAffine.Equation (longPointX E W T z) (longPointY E W T z) := by
      rw [equation_iff]
      linear_combination h.1
    rw [longGroupPoint_some E W T z hn eq]
    exact h.2.2.2.2.1
  have hi := flowIsometry hp1 ht hq hr
  rw [recover q hq,recover r hr,he,sub_self,norm_zero] at hi
  exact sub_eq_zero.mp (norm_eq_zero.mp hi.symm)

#print axioms longGroupInj
end Q484.HeightDisk
