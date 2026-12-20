import Q484.HeightDisk.DiskValue

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
noncomputable section
set_option maxHeartbeats 1100000

def frameExp (t q : K) := hValue (hExpSeries (hJetKernel (fun _ => 0) t)) q

def rationalFrame (S : PowerSeries K) (z t q : K) :=
  hValue S q * hValue S z / hValue S (z+q) * frameExp t q

theorem frameExp_zero (q : K) : frameExp 0 q = 1 := by
  have hx : hJetKernel (fun _ => (0:K)) 0 = 0 := by
    ext n
    rw [hJetKernel,coeff_mk]
    match n with
    | 0 => simp
    | 1 => simp
    | m+2 => simp
  have he : hExpSeries (0 : PowerSeries K) = 1 := by
    ext n
    rw [hExpSeries_coeff (map_zero _) n, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  rw [frameExp,hx,he,hValue_one]

theorem frameDisk (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (S : PowerSeries K) (hs : UnitBound ((p:ℝ)^3) S)
    (z t q : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    ‖rationalFrame S z t q‖ = 1 ∧ rationalFrame S 0 t q = frameExp t q ∧
    rationalFrame S 0 0 q = 1 := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 ≤ (p:ℝ) := by linarith
  have h1 : UnitBound ((p:ℝ)^3) (1 : PowerSeries K) := by
    refine ⟨map_one _,fun n => ?_⟩
    rw [coeff_one]
    split_ifs with h
    · subst n
      simp
    · simp [pow_nonneg (by positivity : 0 ≤ (p:ℝ)^3)]
  have he := kernel_unit p (fun _ => 0) t 1 (by intro n; simp; positivity)
    (ht.trans ((inv_le_one_of_one_le₀ (one_le_pow₀ hp1)).trans (one_le_pow₀ hp1))) h1
  rw [one_mul] at he
  have hn := (hs.disk hp2 (by decide)).1
  have hu := hn.norm_hValue hq
  have hnz : hValue S q ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have h0 : hValue S 0 = 1 := by
    unfold hValue
    rw [tsum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff,hs.1]
    · intro n hn'
      simp [zero_pow hn']
  refine ⟨?_,?_,?_⟩
  · have hzq := (IsUltrametricDist.norm_add_le_max z q).trans (max_le hz hq)
    rw [rationalFrame,norm_mul,norm_div,norm_mul,hu,hn.norm_hValue hz,
      hn.norm_hValue hzq,frameExp,(he.disk hp2 le_rfl).1.norm_hValue hq]
    norm_num
  · rw [rationalFrame,h0,zero_add,mul_one,div_self hnz,one_mul]
  · rw [rationalFrame,h0,zero_add,mul_one,div_self hnz,frameExp_zero,one_mul]

#print axioms frameDisk
end
end Q484.HeightDisk
