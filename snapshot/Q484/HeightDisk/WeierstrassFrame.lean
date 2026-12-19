import Q484.HeightDisk.ModelFrame
import Q484.HeightDisk.LongWExists
import Q484.HeightDisk.FormalFlowExists
import Q484.HeightDisk.InfinityChart

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1700000

theorem weierstrassFrame (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1) :
    ∃ W T : PowerSeries K, LongWEquation E W ∧
      InfinityChart E (X^3 * W) ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      UnitBound 1 W⁻¹ ∧ UnitBound (p:ℝ) T ∧
      ∀ z t q : K, ‖z‖ ≤ ((p:ℝ)^6)⁻¹ → ‖t‖ ≤ ((p:ℝ)^6)⁻¹ →
        ‖q‖ ≤ ((p:ℝ)^6)⁻¹ →
        let F := longX W⁻¹ T E.b₂
        let U := sSeries F
        let V := sigmaSeries F
        let S := scalarSeries F
        rationalFrame S z t q =
          hValue U q * hValue U z / hValue U (z+q) *
          (hValue V (z+q) / (hValue V z * hValue V q)) * frameExp t q ∧
        ‖rationalFrame S z t q‖ = 1 ∧ rationalFrame S 0 t q = frameExp t q ∧
        rationalFrame S 0 0 q = 1 := by
  obtain ⟨W,hw,_⟩ := longW_existsUnique E
  obtain ⟨T,hflow⟩ := formalFlowExists (longField E W)
  obtain ⟨ha0,ha,ht,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  refine ⟨W,T,hw,?_,hflow,⟨ha0,fun n => by simpa using ha n⟩,ht,?_⟩
  · unfold InfinityChart
    unfold LongWEquation at hw
    linear_combination X^3 * hw
  · exact modelFrame p E W T h1 h2 h3 h4 h6 hw hflow

#print axioms weierstrassFrame
end Q484.HeightDisk
