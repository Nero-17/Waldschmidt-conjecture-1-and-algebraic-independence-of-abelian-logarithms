import Q484.HeightDisk.LongXNorm
import Q484.HeightDisk.ValueYNorm

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
noncomputable section

def longPointX (E : WeierstrassCurve K) (W T : PowerSeries K) (q : K) : K :=
  hValue (longX W⁻¹ T E.b₂) q / q^2 - E.b₂/12

def longPointY (E : WeierstrassCurve K) (W T : PowerSeries K) (q : K) : K :=
  (-2 * hValue (ySeries (longX W⁻¹ T E.b₂)) q / q^3 - E.a₁*longPointX E W T q - E.a₃)/2

theorem longPoint (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0) :
    let x := longPointX E W T q
    let y := longPointY E W T q
    (y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆) ∧
    ‖x‖ = (‖q‖^2)⁻¹ ∧ ‖y‖ = (‖q‖^3)⁻¹ ∧ y ≠ 0 ∧
    q * hValue T q = -x/y ∧ ‖-1/y‖ = ‖q‖^3 := by
  obtain ⟨he,ht,hn⟩ := longAffineValue p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
  have hx := longXNorm p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
  exact ⟨he,hx,valueYNorm q _ _ _ ht hn hx hne⟩

#print axioms longPoint
end
end Q484.HeightDisk
