import Q484.HeightFull.MarkedOrbitLocalMatched
import Q484.HeightFull.TwistPrincipalUnit
import Q484.HeightDisk.PointGroup
import Q484.HeightDisk.SmallUnit
import Q484.HeightFull.VectorDiskTail
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000

private theorem waveDiskTiny (p : ℝ) (hp : 1 < p) (q : K) (hq : ‖q‖ ≤ (p^43)⁻¹)
    (F : PowerSeries K) (h : UnitBound (p^2) F) :
    ‖hValue F q - (1 + coeff 1 F * q)‖ ≤ (p^39)⁻¹ * ‖q‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr : p^2 * ‖q‖ < 1 := by
    calc
      _ ≤ p^2 * (p^43)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (p^41)⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide))
  have hs := hValue_summable (P := F) (A := 1) (B := p^2) (q := q)
    (fun n => by simpa using h.2 n) (by positivity) hr
  have htail := (hasSum_nat_add_iff' 2).mpr hs.of_norm.hasSum
  have hc : coeff 0 F = 1 := by rw [coeff_zero_eq_constantCoeff,h.1]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hc,pow_zero,mul_one,pow_one] at htail
  unfold hValue
  rw [← htail.tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (h.2 (n+2)) (by positivity : 0 ≤ ‖q‖^(n+2))).trans ?_
  rw [← mul_pow,pow_add]
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hr.le)).trans ?_
  calc
    _ = (p^4 * ‖q‖) * ‖q‖ := by ring
    _ ≤ (p^4 * (p^43)⁻¹) * ‖q‖ := by gcongr
    _ = _ := by field_simp

private theorem twistTiny (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (deep : ‖q‖ ≤ ((p:ℝ)^43)⁻¹) :
    ‖longL E W T q - 1 / (-2 * longShortX E W T q / longShortY E W T q)‖ ≤ ((p:ℝ)^39)⁻¹ := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨ha0,ha,ht,ha1,ht1,hb2,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  let F := longX W⁻¹ T E.b₂
  have hs := (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb2).2.2.2.2.1
  have hz := waveDiskTiny p hp1 q deep (zetaSeries F) (vectorDiskZetaBound F p hp1 hs)
  rw [zetaSeries_linear,zero_mul,add_zero] at hz
  have hv : hValue (zetaSeries F) q = q * longL E W T q := by
    have h : hValue (scaledZeta F q) 1 = q⁻¹ * hValue (zetaSeries F) q := by
      rw [← hValue_rescale q (zetaSeries F),scaledZeta,hValue,hValue,← tsum_mul_left]
      exact tsum_congr fun n => by rw [coeff_C_mul,mul_assoc]
    rw [← (zetaValue p E W T h1 h2 h3 h4 h6 hw hflow q hq hn).2,h,mul_inv_cancel_left₀ hn]
  obtain ⟨hx,hlin,hy,_⟩ := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb2
  have sub (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
    simpa only [sub_eq_add_neg,norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)
  have ax := waveDiskTiny p hp1 q deep F (hx.mono hp1.le (le_self_pow₀ hp1.le (by decide)))
  have ay := waveDiskTiny p hp1 q deep (ySeries F) hy
  rw [hlin,zero_mul,add_zero] at ax
  rw [ySeries_one F hlin,zero_mul,add_zero] at ay
  have ux : ‖hValue F q‖ = 1 := smallUnit_hValue (by exact_mod_cast hp.out.two_le) F
    (by rw [coeff_zero_eq_constantCoeff_apply]; exact hx.1)
    (hx.mono hp1.le (le_self_pow₀ hp1.le (by decide : 5 ≠ 0))).2 hq
  have nx := norm_ne_zero_iff.mp (ux.trans_ne one_ne_zero)
  have xy : ‖hValue (ySeries F) q / hValue F q - 1‖ ≤ ((p:ℝ)^39)⁻¹ * ‖q‖ := by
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

end Q484.HeightDisk
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries Q484.Signed Filter Topology
open scoped Classical
local instance waveTinyPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (B : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p.val])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
set_option maxHeartbeats 2600000
theorem rankStopWaveFinishTorTiny (hB : B.Δ ≠ 0)
    [top : ∀ w, TopologicalSpace (bernardiFibre B w)]
    [IsTopologicalAddGroup (bernardiFibre B p)] [CompactSpace (bernardiFibre B p)]
    [T2Space (bernardiFibre B p)] [TotallyDisconnectedSpace (bernardiFibre B p)]
    (topology : ∀ w, top w = rankProjectiveTopology B w)
    {R₀ : PowerSeries ℚ} (chart : SigmaFormalChart (bernardiCurve B) R₀)
    (q : (M).toAffine.Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint B p.val) (𝓝 0),
      q A = bernardiActualLog B p.val chart (bernardiActualPoint B p.val A))
    {I : Type} [Fintype I] [LinearOrder I] (R : I → (M).toAffine.Point)
    (free : LinearIndependent ℤ R) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → k ∣ n →
    let P := fun i => n • R i
    let s := markedOrbitS M
    let r := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R₀
    let t := fun x => cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[p.val])) r (q x) - 1 / (s x : ℚ_[p.val])
    ∀ i, ‖t (P i)‖ ≤ ((p.val:ℝ)^39)⁻¹ := by
  haveI : (E).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hB
  obtain ⟨W,T,hw,hflow,m,hm,log,_,same,_,law,_,run⟩ :=
    markedOrbitLocalAligned p.val B chart q eq
  obtain ⟨k,hk,near⟩ := markedOrbitChiNear B p topology chart q eq
  have hp := p.property.pos
  refine ⟨(m*k)*p.val^33,Nat.mul_pos (Nat.mul_pos hm hk) (pow_pos hp _),?_⟩
  intro n hn hd P s r t i
  have hmk := dvd_trans (dvd_mul_right (m*k) (p.val^33)) hd
  have hmn := dvd_trans (dvd_mul_right m k) hmk
  have hkn := dvd_trans (dvd_mul_left k m) hmk
  have hs := (run R free n hn hmn).1 i
  obtain ⟨nz,hv,chi⟩ := near n hkn (R i) (cm_point_free free i n hn)
  have deep : ‖q (P i)‖ ≤ ((p.val:ℝ)^43)⁻¹ := by
    unfold P
    obtain ⟨j,hj⟩ := hd
    rw [hj, mul_comm (m*k), mul_assoc, mul_smul, map_nsmul, nsmul_eq_mul,
      norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, ← same, AddMonoidHom.comp_apply, map_nsmul]
    have hb := (law (m*k*j) (dvd_mul_of_dvd_left (dvd_mul_right m k) j)
      (bernardiActualPoint B p.val (R i))).1
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (p.val:ℝ)⁻¹ ^ 33)).trans
      (by rw [inv_pow, ← mul_inv, ← pow_add])
  have h₁ : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_le
  have hq : ‖q (P i)‖ ≤ ((p.val:ℝ)^6)⁻¹ :=
    deep.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h₁ (by decide)))
  have h1 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₁
  have h2 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₂
  have h3 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₃
  have h4 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₄
  have h6 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₆
  have hX := markedOrbitLongX B p.val chart W T hw hflow
  have hz := chi.trans (markedOrbitZeta p.val E W T h1 h2 h3 h4 h6 hw hflow
    (q (P i)) hq nz _ hX hv)
  have he : t (P i) = longL E W T (q (P i)) -
      1 / (-2 * longShortX E W T (q (P i)) / longShortY E W T (q (P i))) :=
    congrArg₂ (· - ·) hz (congrArg (fun u => 1 / u) hs)
  rw [he]
  exact twistTiny p.val E W T h1 h2 h3 h4 h6 hw hflow _ hq nz deep

#print axioms rankStopWaveFinishTorTiny
end Q484.HeightFull
