import Q484.HeightDisk.FrameRatio
import Q484.Mixed.ExpTail

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem frameExp_coeff (t : K) (n : ℕ) :
    coeff n (hExpSeries (hJetKernel (fun _ => 0) t)) = (-t)^n / (n.factorial : K) := by
  have hl : hJetKernel (fun _ => 0) t = C (-t) * X := by
    ext m
    rw [hJetKernel,coeff_mk,coeff_C_mul]
    match m with
    | 0 => simp
    | 1 => simp
    | k+2 => simp [coeff_X]
  rw [hExpSeries_coeff (hJetKernel_zero _ _) n,hl,Finset.sum_eq_single n]
  · rw [mul_pow,← map_pow,coeff_C_mul,coeff_X_pow]
    simp
  · intro k _ hk
    rw [mul_pow,← map_pow,coeff_C_mul,coeff_X_pow]
    simp [hk,Ne.symm hk]
  · simp

theorem frameExp_eq_exp (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (t q : K) (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    frameExp t q = NormedSpace.exp (-t*q) := by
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
  have hsmall : ‖-t*q‖ ≤ (p:ℝ)⁻¹ / 2 := by
    rw [norm_mul,norm_neg]
    have hq1 := hq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le))
    refine (mul_le_of_le_one_right (norm_nonneg _) hq1).trans (ht.trans ?_)
    rw [div_eq_mul_inv,← mul_inv]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left hp2 (by positivity)).trans
      (by simpa only [sq] using pow_le_pow_right₀ hp1.le (show 2 ≤ (6:ℕ) by decide))
  have hs := (Q484.Mixed.exp_hasSum_half hp.out (hnorm.trans_lt hr)
    (by positivity) hr.le hpow hsmall).1
  rw [frameExp,hValue,← hs.tsum_eq]
  apply tsum_congr
  intro n
  rw [frameExp_coeff,mul_pow,div_mul_eq_mul_div]

theorem rationalFrame_exp (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {U V : PowerSeries K} (hu : UnitBound ((p:ℝ)^3) U) (hv : UnitBound ((p:ℝ)^3) V)
    (z t q : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    rationalFrame (U * V⁻¹) z t q =
      hValue U q * hValue U z / hValue U (z+q) *
      (hValue V (z+q) / (hValue V z * hValue V q)) * NormedSpace.exp (-t*q) := by
  rw [rationalFrame_eq (p := (p:ℝ)) (by exact_mod_cast hp.out.two_le) hu hv z t q hz hq,
    frameExp_eq_exp p t q ht hq]

#print axioms rationalFrame_exp
#print axioms frameExp_eq_exp
end Q484.HeightDisk
