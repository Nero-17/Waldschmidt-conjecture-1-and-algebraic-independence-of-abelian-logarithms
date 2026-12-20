import JKError

open Filter Real
open scoped Topology

namespace Q484.Crystal.NeroFirstCopy

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem chain_decay_log {ι : Type*} {l : Filter ι}
    (U B : ι → ℝ) (hU : Tendsto U l atTop)
    (hB : ∀ᶠ i in l, 0 < B i ∧ log (B i) ≤ -(102 * log (U i))) :
    Tendsto (fun i => B i * U i ^ 101) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hU) ?_ ?_
  · filter_upwards [hB, hU.eventually (eventually_gt_atTop (0 : ℝ))] with i hb hu
    exact mul_nonneg hb.1.le (pow_nonneg hu.le _)
  · filter_upwards [hB, hU.eventually (eventually_gt_atTop (0 : ℝ))] with i hb hu
    change B i * U i ^ 101 ≤ (U i)⁻¹
    apply (Real.log_le_log_iff (mul_pos hb.1 (pow_pos hu _)) (inv_pos.mpr hu)).mp
    rw [Real.log_mul hb.1.ne' (pow_pos hu 101).ne', Real.log_pow, Real.log_inv]
    norm_num
    linarith [hb.2]

theorem chain_decay_rounding {ι : Type*} {l : Filter ι}
    (U : ι → ℝ) (hU : Tendsto U l atTop) :
    Tendsto (fun i => (2 : ℝ) ^ (-(U i ^ 350)) * U i ^ 101) l (𝓝 0) := by
  apply chain_decay_log U (fun i => (2 : ℝ) ^ (-(U i ^ 350))) hU
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  filter_upwards [hU.eventually (eventually_ge_atTop (1 : ℝ)),
    hU.eventually (eventually_ge_atTop (102 / log 2))] with i hu hbig
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  change log ((2 : ℝ) ^ (-(U i ^ 350))) ≤ _
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hp : 0 < U i := by linarith
  have hpow : U i ^ 2 ≤ U i ^ 350 := pow_le_pow_right₀ hu (by decide)
  have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ h2).mp hbig) hp.le
  have hsq := mul_le_mul_of_nonneg_right hpow h2.le
  linarith [Real.log_le_sub_one_of_pos hp]

theorem chain_decay_quantization {ι : Type*} {l : Filter ι}
    (U D : ι → ℝ) (a : ℝ) (ha : 0 < a) (hU : Tendsto U l atTop)
    (hD : ∀ᶠ i in l, 1 < D i)
    (hscale : Tendsto (fun i => log (U i) / log (D i)) l (𝓝 0)) :
    Tendsto (fun i => D i ^ (-a / 2) * U i ^ 101) l (𝓝 0) := by
  apply chain_decay_log U (fun i => D i ^ (-a / 2)) hU
  filter_upwards [hD, hscale.eventually (gt_mem_nhds
    (show (0 : ℝ) < a / 204 by positivity))] with i hd hi
  have hd' : 0 < D i := by linarith
  refine ⟨Real.rpow_pos_of_pos hd' _, ?_⟩
  change log (D i ^ (-a / 2)) ≤ _
  rw [Real.log_rpow hd']
  change log (U i) / log (D i) < a / 204 at hi
  have h := (div_lt_iff₀ (Real.log_pos hd)).mp hi
  linarith

theorem chain_error_of_log_scale {ι : Type*} {l : Filter ι}
    (U D E Y : ι → ℝ) (b q : ι → ℕ) (a : ℝ) (ha : 0 < a)
    (hU : Tendsto U l atTop) (hD : ∀ᶠ i in l, 1 < D i)
    (hscale : Tendsto (fun i => log (U i) / log (D i)) l (𝓝 0))
    (hE : ∀ᶠ i in l, 0 ≤ E i ∧ E i ≤ (2 : ℝ) ^ (-(U i ^ 350)))
    (hY : ∀ᶠ i in l, 1 ≤ Y i)
    (hb : ∀ᶠ i in l, (b i : ℝ) / (b i + (q i : ℝ)) ≤ D i ^ (-a / 2)) :
    let ρ := fun i => log (1 + 3 * (E i / Y i)) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    Tendsto (fun i => ρ i * U i ^ 101) l (𝓝 0) ∧
      ∀ᶠ i in l, ρ i ≤ 2 / 3 :=
  chain_error_from_rounding U D E Y b q a hU hE hY hb
    (chain_decay_rounding U hU) (chain_decay_quantization U D a ha hU hD hscale)

end Q484.Crystal.NeroFirstCopy
