import Q484.HeightDisk.LongPoint
import Q484.HeightDisk.FlowOnto
import Q484.HeightDisk.AffineUnique
import Q484.HeightDisk.LongPointPreimage

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1500000

theorem chosenShortParam (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y : K) (he : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)
    (hy : y ≠ 0) (hsmall : ‖-1/y‖ < 1) (ht : ‖-x/y‖ ≤ ((p:ℝ)^6)⁻¹) :
    let X₀ := x + E.b₂/12
    let Y₀ := 2*y + E.a₁*x + E.a₃
    X₀ ≠ 0 ∧ Y₀ ≠ 0 ∧ -2*X₀/Y₀ ≠ 0 ∧ ‖-2*X₀/Y₀‖ = ‖-x/y‖ := by
  intro X₀ Y₀
  obtain ⟨q,⟨hq,hne,hx,hy'⟩,_⟩ :=
    longPointPreimage p E W T h1 h2 h3 h4 h6 hw hflow x y he hy hsmall ht
  obtain ⟨ha0,ha,ht₀,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hd := longDisk p W⁻¹ T E.a₁ E.b₂ ha0 ha ht₀ ha1 ht1 hb
  let U := longX W⁻¹ T E.b₂
  have hU : ‖hValue U q‖ = 1 := hd.1.1.norm_hValue hq
  have hV : ‖hValue (ySeries U) q‖ = 1 := hd.2.1.1.norm_hValue hq
  have hX : X₀ = hValue U q / q^2 := by
    unfold X₀
    rw [← hx, longPointX, sub_add_cancel]
  have hY : Y₀ = -2 * hValue (ySeries U) q / q^3 := by
    unfold Y₀
    rw [← hy',← hx,longPointY]
    dsimp only [U]
    ring
  have hU' : hValue U q ≠ 0 := norm_ne_zero_iff.mp (hU.trans_ne one_ne_zero)
  have hV' : hValue (ySeries U) q ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hX' : X₀ ≠ 0 := by rw [hX]; exact div_ne_zero hU' (pow_ne_zero _ hne)
  have hY' : Y₀ ≠ 0 := by rw [hY]; exact div_ne_zero (mul_ne_zero (by norm_num) hV') (pow_ne_zero _ hne)
  refine ⟨hX',hY',div_ne_zero (mul_ne_zero (by norm_num) hX') hY',?_⟩
  have hs : -2*X₀/Y₀ = q * hValue U q / hValue (ySeries U) q := by
    rw [hX,hY]
    field_simp
  have hnx : ‖x‖ = (‖q‖^2)⁻¹ := by
    rw [← hx]
    exact (longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hne).2.1
  have hny : ‖y‖ = (‖q‖^3)⁻¹ := by
    rw [← hy']
    exact (longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hne).2.2.1
  rw [hs,norm_div,norm_mul,hU,hV,mul_one,div_one,norm_div,norm_neg,hnx,hny]
  have hq' := norm_ne_zero_iff.mpr hne
  field_simp

#print axioms chosenShortParam
end Q484.HeightDisk
