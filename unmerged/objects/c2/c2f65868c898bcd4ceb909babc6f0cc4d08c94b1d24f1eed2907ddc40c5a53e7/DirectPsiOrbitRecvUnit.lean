import Q484.HeightFull.ChosenTorusCoordinate
import Q484.HeightDisk.DiskValue
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
theorem recv_exp_unit (r : K) (ha : ‖r‖ ≤ ((p:ℝ)^2)⁻¹) : ‖NormedSpace.exp r‖ = 1 := by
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
  have hsmall : ‖r‖ ≤ (p:ℝ)⁻¹ / 2 := by
    refine ha.trans ?_
    rw [div_eq_mul_inv,← mul_inv,pow_two]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left hp2 (by positivity))
  have hh := Q484.Mixed.exp_tail_half hp.out (hnorm.trans_lt hr)
    (by positivity) hr.le hpow hsmall 1
  simp at hh
  have hu := IsUltrametricDist.norm_add_le_max (NormedSpace.exp r - 1) 1
  rw [sub_add_cancel,norm_one] at hu
  have hl := IsUltrametricDist.norm_add_le_max (1 - NormedSpace.exp r) (NormedSpace.exp r)
  rw [sub_add_cancel,norm_one,norm_sub_rev] at hl
  exact le_antisymm (hu.trans (max_le (by linarith) le_rfl))
    ((le_max_iff.mp hl).resolve_left (by linarith))

theorem recv_torus_unit {F : Type} [Field F] (σ : F →+* K) (root ρ : F)
    {N : ℕ} (hn : N ≠ 0) (ht : root^N = 1)
    (X : ℕ → K) (b q r : K) (S : PowerSeries K)
    (hx : ∀ m, ‖X m‖ ≤ ((p:ℝ)^3)^(m+1)) (hb : ‖b‖ ≤ (p:ℝ)^3)
    (hs : UnitBound ((p:ℝ)^3) S)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hr : ‖r‖ ≤ ((p:ℝ)^2)⁻¹)
    (hv : σ root * NormedSpace.exp r * hValue (S * hExpSeries (hJetKernel X b)) q = σ ρ)
    (sign : Bool) : ‖σ (if sign then ρ else ρ⁻¹)‖ = 1 := by
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have ha : ‖σ root‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp
    rw [← norm_pow,← map_pow,ht,map_one,norm_one,one_pow]
  have hu : ‖σ ρ‖ = 1 := by
    rw [← hv,norm_mul,norm_mul,ha,recv_exp_unit p r hr,
      ((kernel_unit p X b S hx hb hs).disk h2 le_rfl).1.norm_hValue hq,one_mul,one_mul]
  cases sign <;> simp [hu]
end Q484.Signed.Direct
