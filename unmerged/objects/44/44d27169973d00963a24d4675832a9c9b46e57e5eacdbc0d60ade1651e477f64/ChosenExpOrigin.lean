import Q484.HeightFull.ChosenEndpointTorus
import Q484.Mixed.ExpTail
namespace Q484.Signed.Direct
open Q484.HeightGrid MvPowerSeries
variable {d : ℕ} {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
set_option maxHeartbeats 1200000

theorem chosenExpOrigin (a : MvPowerSeries (Fin d) K)
    (ha : ‖constantCoeff a‖ ≤ ((p:ℝ)^2)⁻¹) :
    constantCoeff (chosenTotalExpValue a) = NormedSpace.exp (constantCoeff a) := by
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
  have hsmall : ‖constantCoeff a‖ ≤ (p:ℝ)⁻¹ / 2 := by
    refine ha.trans ?_
    rw [div_eq_mul_inv,← mul_inv,pow_two]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left hp2 (by positivity))
  have hs := (Q484.Mixed.exp_hasSum_half hp.out (hnorm.trans_lt hr)
    (by positivity) hr.le hpow hsmall).1
  rw [← hs.tsum_eq]
  change (∑' i : ℕ, ((i.factorial : K)⁻¹) * coeff 0 (a^i)) = _
  exact tsum_congr fun i => by rw [coeff_zero_eq_constantCoeff,map_pow,div_eq_mul_inv,mul_comm]

theorem chosenExpOriginAdd (a b : MvPowerSeries (Fin d) K)
    (ha : ‖constantCoeff a‖ ≤ ((p:ℝ)^2)⁻¹)
    (hb : ‖constantCoeff b‖ ≤ ((p:ℝ)^2)⁻¹) :
    constantCoeff (chosenTotalExpValue (a+b)) =
      NormedSpace.exp (constantCoeff a) * NormedSpace.exp (constantCoeff b) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hrm : (p:ℝ)*((p:ℝ)^2)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity),pow_two]
    exact lt_mul_self hp1
  have hf (i : ℕ) : ‖((i.factorial : K)⁻¹)‖ ≤ (p:ℝ)^i := by
    rw [norm_inv]
    simpa only [one_div,inv_pow,inv_inv] using
      (one_div_le_one_div_of_le (by positivity) (hJet_factorial p K i))
  rw [chosenTotalExpValue_add a b (by positivity) ha hb hp0.le hrm hf,map_mul,
    chosenExpOrigin p a ha,chosenExpOrigin p b hb]
#print axioms chosenExpOriginAdd
end Q484.Signed.Direct
