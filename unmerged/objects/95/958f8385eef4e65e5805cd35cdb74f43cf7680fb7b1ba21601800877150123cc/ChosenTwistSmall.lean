import Q484.HeightFull.TwistPrincipalUnit
import Q484.HeightDisk.PointGroup
import Q484.HeightDisk.SmallUnit
import Q484.HeightFull.VectorDiskTail
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000

theorem twistSmall (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (deep : ‖q‖ ≤ ((p:ℝ)^10)⁻¹) :
    ‖longL E W T q - 1 / (-2 * longShortX E W T q / longShortY E W T q)‖ ≤ ((p:ℝ)^6)⁻¹ := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨ha0,ha,ht,ha1,ht1,hb2,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  let F := longX W⁻¹ T E.b₂
  have hs := (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb2).2.2.2.2.1
  have hz := vectorDiskTail p hp1 q deep (zetaSeries F) (vectorDiskZetaBound F p hp1 hs)
  rw [zetaSeries_linear,zero_mul,add_zero] at hz
  have hv : hValue (zetaSeries F) q = q * longL E W T q := by
    have h : hValue (scaledZeta F q) 1 = q⁻¹ * hValue (zetaSeries F) q := by
      rw [← hValue_rescale q (zetaSeries F),scaledZeta,hValue,hValue,← tsum_mul_left]
      exact tsum_congr fun n => by rw [coeff_C_mul,mul_assoc]
    rw [← (zetaValue p E W T h1 h2 h3 h4 h6 hw hflow q hq hn).2,h,mul_inv_cancel_left₀ hn]
  obtain ⟨hx,hlin,hy,_⟩ := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb2
  have sub (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
    simpa only [sub_eq_add_neg,norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)
  have ax := vectorDiskTail p hp1 q deep F (hx.mono hp1.le (le_self_pow₀ hp1.le (by decide)))
  have ay := vectorDiskTail p hp1 q deep (ySeries F) hy
  rw [hlin,zero_mul,add_zero] at ax
  rw [ySeries_one F hlin,zero_mul,add_zero] at ay
  have ux : ‖hValue F q‖ = 1 := smallUnit_hValue (by exact_mod_cast hp.out.two_le) F
    (by rw [coeff_zero_eq_constantCoeff_apply]; exact hx.1)
    (hx.mono hp1.le (le_self_pow₀ hp1.le (by decide : 5 ≠ 0))).2 hq
  have nx := norm_ne_zero_iff.mp (ux.trans_ne one_ne_zero)
  have xy : ‖hValue (ySeries F) q / hValue F q - 1‖ ≤ ((p:ℝ)^6)⁻¹ * ‖q‖ := by
    rw [div_sub_one nx,norm_div,ux,div_one,← sub_sub_sub_cancel_right _ _ (1:K)]
    exact (sub _ _).trans (max_le ay ax)
  rw [hv] at hz
  have hX : longShortX E W T q = hValue F q/q^2 := by
    unfold longShortX longPointX F
    ring
  have hY : longShortY E W T q = -2*hValue (ySeries F) q/q^3 := by
    unfold longShortY longPointY F
    ring
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  rw [← norm_mul,hX,hY,one_div,inv_div,show
    (longL E W T q - (-2*hValue (ySeries F) q/q^3) / (-2 * (hValue F q/q^2))) * q =
    (q * longL E W T q - 1) - (hValue (ySeries F) q / hValue F q - 1) by field_simp; ring]
  exact (sub _ _).trans (max_le hz xy)

theorem twistSmall_mul (p : ℕ) [hp : Fact p.Prime] (t r : K)
    (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹) (hr : ‖r‖ ≤ 1) : ‖t*r‖ ≤ Q484.Height.twistRadius p := by
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hr).trans (ht.trans ?_)
  unfold Q484.Height.twistRadius
  split
  · subst p
    norm_num
  · have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
    rw [one_div]
    exact inv_anti₀ (zero_lt_one.trans hp1) (le_self_pow₀ hp1.le (by decide))

#print axioms twistSmall
#print axioms twistSmall_mul
end Q484.HeightDisk

