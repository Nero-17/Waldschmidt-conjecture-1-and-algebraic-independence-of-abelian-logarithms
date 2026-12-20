import Q484.HeightDisk.PointDerivativeY
import Q484.HeightDisk.PointGroup

namespace Q484.HeightDisk
open scoped Classical
open PowerSeries Q484.HeightGrid Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem pointTangent (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0) :
    let x := longPointX E W T q
    let y := longPointY E W T q
    let D := longShortY E W T q
    let H := 2*(3*x^2+2*E.a₂*x+E.a₄-E.a₁*y)+E.a₁*D
    HasDerivAt (longShortX E W T) D q ∧ HasDerivAt (longShortY E W T) H q ∧
    D ≠ 0 ∧ H/(2*D) = E.toAffine.slope x x y y + E.a₁/2 := by
  intro x y D H
  have dx := pointDerivative p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
  have dy := pointDerivativeY p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
  refine ⟨dx.add_const (E.b₂/12), ((dy.const_mul 2).add (dx.const_mul E.a₁)).add_const E.a₃, ?_⟩
  have hd : D ≠ 0 := by
    unfold D longShortY
    obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
    have hy := (longDisk p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb).2.1.1.norm_hValue hq
    have hu : hValue (ySeries (longX W⁻¹ T E.b₂)) q ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
    have he : 2 * longPointY E W T q + E.a₁ * longPointX E W T q + E.a₃ =
        -2 * hValue (ySeries (longX W⁻¹ T E.b₂)) q / q^3 := by
      unfold longPointY
      ring
    rw [he]
    exact div_ne_zero (mul_ne_zero (by norm_num) hu) (pow_ne_zero 3 hne)

  refine ⟨hd,?_⟩
  have hn : y ≠ E.toAffine.negY x y := by
    intro e
    change y = -y - E.a₁*x - E.a₃ at e
    apply hd
    change 2*y + E.a₁*x + E.a₃ = 0
    linear_combination e
  simp only [WeierstrassCurve.Affine.slope, if_pos rfl, hn, if_false]
  have den : y - E.toAffine.negY x y = D := by
    change y - (-y - E.a₁*x - E.a₃) = 2*y + E.a₁*x + E.a₃
    ring
  rw [if_pos trivial, den]
  change (2*(3*x^2+2*E.a₂*x+E.a₄-E.a₁*y)+E.a₁*D)/(2*D) =
    (3*x^2+2*E.a₂*x+E.a₄-E.a₁*y)/D + E.a₁/2
  field_simp
  ring

#print axioms pointTangent
end Q484.HeightDisk


