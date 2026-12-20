import Q484.HeightFull.VectorDiskTail
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000

theorem vectorDiskCoordinate (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (deep : ‖q‖ ≤ ((p:ℝ)^10)⁻¹) (b : K)
    (hb : ‖b - longPointY E W T q / longPointX E W T q - E.a₁/2‖ ≤ ((p:ℝ)^6)⁻¹) :
    ‖b + longL E W T q‖ ≤ ((p:ℝ)^6)⁻¹ := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨ha0,ha,ht,ha1,ht1,hb2,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  let F := longX W⁻¹ T E.b₂
  have hs := (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb2).2.2.2.2.1
  have hz := vectorDiskTail p hp1 q deep (zetaSeries F) (vectorDiskZetaBound F p hp1 hs)
  have hi := ht.inv hp1.le
  have hu := vectorDiskTail p hp1 q deep T⁻¹ (hi.mono hp1.le (le_self_pow₀ hp1.le (by decide)))
  have hc : coeff 1 T⁻¹ = E.a₁/2 := by
    have he : coeff 1 (T * T⁻¹) = 0 := by
      rw [PowerSeries.mul_inv_cancel T (by rw [ht.1]; exact one_ne_zero)]
      simp
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun i j => coeff i T * coeff j T⁻¹)] at he
    simp [Finset.sum_range_succ,coeff_zero_eq_constantCoeff_apply,ht.1,hi.1,ht1] at he
    linear_combination he
  rw [hc] at hu
  rw [zetaSeries_linear,zero_mul,add_zero] at hz
  have hv : hValue (zetaSeries F) q = q * longL E W T q := by
    have h : hValue (scaledZeta F q) 1 = q⁻¹ * hValue (zetaSeries F) q := by
      rw [← hValue_rescale q (zetaSeries F),scaledZeta,hValue,hValue,← tsum_mul_left]
      exact tsum_congr fun n => by rw [coeff_C_mul,mul_assoc]
    rw [← (zetaValue p E W T h1 h2 h3 h4 h6 hw hflow q hq hn).2,h,mul_inv_cancel_left₀ hn]
  have htinv := (ht.mono hp1.le (le_self_pow₀ hp1.le (by decide : 5 ≠ 0))).hValue_inv
    (by exact_mod_cast hp.out.two_le) hq
  obtain ⟨_,hx,_,ny,xy,_⟩ := longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hn
  have nx : longPointX E W T q ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne
    (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))))
  have huval : hValue T⁻¹ q = -(longPointY E W T q / longPointX E W T q) * q := by
    have eq := congrArg (fun t => t * hValue T⁻¹ q) xy

    rw [mul_assoc,htinv,mul_one] at eq
    field_simp at eq ⊢
    linear_combination eq
  rw [huval] at hu
  rw [hv] at hz
  have sub := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz ((norm_neg _).trans_le hu))
  have err : ‖longL E W T q + longPointY E W T q / longPointX E W T q + E.a₁/2‖ ≤ ((p:ℝ)^6)⁻¹ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
    rw [← norm_mul]
    convert sub using 2
    ring
  convert (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb err) using 2
  ring
#print axioms vectorDiskCoordinate
end Q484.HeightDisk



