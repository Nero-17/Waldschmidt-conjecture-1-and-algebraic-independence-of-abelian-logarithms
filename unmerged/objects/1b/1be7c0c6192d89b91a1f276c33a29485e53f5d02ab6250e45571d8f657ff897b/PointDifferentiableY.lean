import Q484.HeightDisk.LongPoint
import Q484.HeightDisk.AffineDerivative
import Q484.HeightDisk.ValueDerivative

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
theorem pointDifferentiableY (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0) :
    DifferentiableAt K (longPointY E W T) q := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hs : (p:ℝ) ≤ (p:ℝ)^2 := le_self_pow₀ hp1.le (by decide)
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hu := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb
  have hx := ((hu.1.mono hp1.le hs).hasDerivAt hp1 hq).differentiableAt
  have hy := (hu.2.2.1.hasDerivAt hp1 hq).differentiableAt
  have dx : DifferentiableAt K (longPointX E W T) q :=
    (hx.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hne)).sub_const _
  exact ((((hy.const_mul (-2)).div (differentiableAt_id.pow 3) (pow_ne_zero 3 hne)).sub
    (dx.const_mul E.a₁)).sub_const E.a₃).div_const 2

#print axioms pointDifferentiableY
end Q484.HeightDisk
