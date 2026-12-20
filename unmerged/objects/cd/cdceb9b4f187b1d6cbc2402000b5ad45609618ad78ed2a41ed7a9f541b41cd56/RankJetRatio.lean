import Q484.HeightComplex.RankJetPrimitive
import Q484.HeightDisk.TranslatedDisk
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid NormedSpace
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 2000000
theorem rankJetCoeff (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (x : ℕ → K) (b : K) (hx : ∀ n, ‖x n‖ ≤ ((p:ℝ)^3)^(n+1)) (hb : ‖b‖ ≤ (p:ℝ)^3) :
    ∀ n, ‖coeff n (hJetKernel x b)‖ ≤ ((p:ℝ)^4)^n := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans_le hp1
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have hk : ∀ n, ‖coeff n (hJetKernel x b)‖ ≤ ((p:ℝ)^4)^n := by
    intro n
    rw [hJetKernel, coeff_mk]
    match n with
    | 0 => simp
    | 1 =>
      simp only [norm_neg, pow_one]
      exact hb.trans (pow_le_pow_right₀ hp1 (by decide : 3 ≤ 4))
    | m+2 =>
      have h := hJet_div_bound (x m) (m+2) 0 hp3
        ((hx m).trans (pow_le_pow_right₀ hp3 (by omega))) (inv_pos.mpr hp0) (hJet_factorial p K)
      rw [div_inv_eq_mul, ← pow_succ] at h
      simpa using h

  exact hk

theorem rankJetRatio (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ z t q : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (S : PowerSeries K) (hs : UnitBound ((p:ℝ)^3) S)
    (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    let V := hExpSeries (hJetKernel x (b 0))
    hValue (S * hExpSeries (hJetKernel (jetShift x z) (jetShiftB b z t 0))) q /
      hValue (S * V) q = exp (-t*q) * hValue V (z+q) / (hValue V z * hValue V q) := by
  intro V
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 < (p:ℝ) := by linarith
  have hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',Padic.norm_p]
  letI : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨(p:K)⁻¹,by rw [norm_inv,hnorm,inv_inv]; exact hp1⟩ }
  have hr := inv_lt_one_of_one_lt₀ hp1
  have hpow : ((p:ℝ)⁻¹)^(p-1) ≤ ‖(p:K)‖ := by
    rw [hnorm]
    exact pow_le_of_le_one (by positivity) hr.le (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  have ball (a : K) (ha : ‖a‖ ≤ (p:ℝ)⁻¹ / 2) :
      a ∈ Metric.eball (0 : K) (expSeries K K).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ (Q484.Mixed.expSeries_radius_ge_of_pow hp.out (hnorm.trans_lt hr)
      (r := ⟨(p:ℝ)⁻¹,by positivity⟩) hr.le hpow)
    exact ENNReal.coe_lt_coe.mpr (show ‖a‖₊ < _ from ha.trans_lt (half_lt_self (by positivity)))
  have small : ‖-t*q‖ ≤ (p:ℝ)⁻¹ / 2 := by
    rw [norm_mul,norm_neg]
    have hq1 := hq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le))
    refine (mul_le_of_le_one_right (norm_nonneg _) hq1).trans (ht.trans ?_)
    rw [div_eq_mul_inv,← mul_inv]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left hp2 (by positivity)).trans
      (by simpa only [sq] using pow_le_pow_right₀ hp1.le (show 2 ≤ (6:ℕ) by decide))
  have bounds := jet.bound (one_le_pow₀ hp1.le) hx hy hb hg
  have hX := fun n => (bounds n).1
  obtain ⟨hu,_,hv⟩ := translateJet_bounds p jet hx hy hb hg hz ht
  have hk := rankJetCoeff p x (b 0) hX hb
  have hu' := rankJetCoeff p _ _ hu hv
  have hzq := (IsUltrametricDist.norm_add_le_max z q).trans (max_le hz hq)
  have hval := hValue_exp p _ (hJetKernel_zero x (b 0)) hk
  have hmem := hValue_exp_bound p _ (hJetKernel_zero x (b 0)) hk
  have he := congrArg exp (rankJetPrimitive p (t:=t) jet (fun n => (bounds n).2.2) hz hq)
  rw [exp_add_of_mem_ball (ball _ (hValue_exp_bound p _ (hJetKernel_zero _ _) hu' q hq))
    (ball _ (hmem z hz)),exp_add_of_mem_ball (ball _ (hmem _ hzq)) (ball _ small)] at he
  have hn (a : K) (ha : ‖a‖ ≤ (p:ℝ)⁻¹ / 2) : exp a ≠ 0 := by
    have h := exp_add_of_mem_ball (ball a ha) (ball (-a) (by rwa [norm_neg]))
    rw [add_neg_cancel,exp_zero] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  have hS : hValue S q ≠ 0 := norm_ne_zero_iff.mp (by
    rw [(hs.disk hp2 (by decide : 3 ≤ 5)).1.norm_hValue hq]; exact one_ne_zero)
  unfold V
  rw [jet_hValue_exp p _ _ _ hu hv hs q hq,jet_hValue_exp p _ _ _ hX hb hs q hq,
    hval _ hzq,hval _ hz,hval _ hq,mul_div_mul_left _ _ hS]
  rw [mul_comm (exp (-t*q)),← he,mul_comm _ (exp (hValue (hJetKernel x (b 0)) z)),mul_div_mul_left _ _ (hn _ (hmem z hz))]
#print axioms rankJetRatio
end Q484.HeightDisk

