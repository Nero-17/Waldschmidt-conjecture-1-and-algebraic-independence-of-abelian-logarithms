import Q484.HeightDisk.LongFrame
import Q484.HeightDisk.LongW
import Q484.HeightDisk.LongField
import Q484.HeightDisk.FormalFlow
import Q484.HeightDisk.ShiftedFactorial

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
set_option maxHeartbeats 1700000

theorem modelCoefficients (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W)) :
    constantCoeff W⁻¹ = 1 ∧ (∀ n, ‖coeff n W⁻¹‖ ≤ 1) ∧ UnitBound (p:ℝ) T ∧
      coeff 1 W⁻¹ = -E.a₁ ∧ coeff 1 T = -E.a₁ / 2 ∧ ‖E.b₂‖ ≤ 1 ∧ ‖E.b₄‖ ≤ 1 := by
  obtain ⟨hw0,hw1⟩ := longW E W h1 h2 h3 h4 h6 hw
  obtain ⟨ha0,ha,ha1⟩ := inverseW W E.a₁ hw0 hw1
  obtain ⟨hv,hv1⟩ := longField_bound E W h1 h2 h3 h4 h6 hw0
  obtain ⟨ht0,ht1,ht⟩ := formalFlow (longField E W) T hv hflow
  refine ⟨ha0,ha,flowCoeff p T ht0 ht,ha1,?_,long_b_integral E h1 h2 h3 h4⟩
  rw [eq_div_iff (by norm_num : (2:K) ≠ 0),mul_comm,ht1,hv1]

variable [CompleteSpace K]

theorem modelFrame (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (z t q : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    let F := longX W⁻¹ T E.b₂
    let U := sSeries F
    let V := sigmaSeries F
    let S := scalarSeries F
    rationalFrame S z t q =
      hValue U q * hValue U z / hValue U (z+q) *
      (hValue V (z+q) / (hValue V z * hValue V q)) * frameExp t q ∧
    ‖rationalFrame S z t q‖ = 1 ∧ rationalFrame S 0 t q = frameExp t q ∧
    rationalFrame S 0 0 q = 1 := by
  obtain ⟨ha0,ha,ht0,ha1,ht1,hb₂,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  exact longFrame p W⁻¹ T E.a₁ E.b₂ ha0 ha ht0 ha1 ht1 hb₂ z t q hz ht hq

#print axioms modelCoefficients
#print axioms modelFrame
end Q484.HeightDisk
