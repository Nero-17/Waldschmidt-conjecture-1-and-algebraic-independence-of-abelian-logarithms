import JKDecay

open Filter Real
open scoped Topology

namespace Q484.Crystal.NeroFirstCopy

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem chain_ceiling_log_bound (X : ℝ) (n : ℕ)
    (hx : 2 ≤ X) (hlarge : ((n : ℝ) + 1) * log 2 ≤ log X) :
    log (⌈X ^ n⌉₊ : ℝ) ≤ log ((2 : ℝ) ^ ((log X / log 2) ^ 2)) := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hp : 1 ≤ X ^ n := one_le_pow₀ hx1
  have hc : 1 ≤ (⌈X ^ n⌉₊ : ℝ) := hp.trans (Nat.le_ceil _)
  have hu : (⌈X ^ n⌉₊ : ℝ) ≤ 2 * X ^ n := by
    have h := Nat.ceil_lt_add_one (pow_nonneg hx0.le n)
    linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ log (2 * X ^ n) := Real.log_le_log (by linarith) hu
    _ = log 2 + (n : ℝ) * log X := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero n hx0.ne'), Real.log_pow]
    _ ≤ ((n : ℝ) + 1) * log X := by
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
    _ ≤ (log X / log 2) * log X :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ h2).mpr hlarge) (Real.log_nonneg hx1)
    _ = _ := by
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      field_simp <;> ring

theorem chain_ceiling_scale {ι : Type*} {l : Filter ι}
    (X D : ι → ℝ) (k : ℕ) (hk : 0 < k)
    (hX : Tendsto X l atTop) (hD : ∀ᶠ i in l, 1 < D i)
    (hRs : Tendsto (fun i => log ((2 : ℝ) ^ ((log (X i) / log 2) ^ 2)) /
      log (D i)) l (𝓝 0)) :
    let U := fun i => (⌈X i ^ (10 * k)⌉₊ : ℝ)
    Tendsto U l atTop ∧ Tendsto (fun i => log (U i) / log (D i)) l (𝓝 0) := by
  intro U
  have hU : Tendsto U l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hX.eventually (eventually_ge_atTop b),
      hX.eventually (eventually_ge_atTop (1 : ℝ))] with i hb hi
    calc
      b ≤ X i := hb
      _ = X i ^ 1 := (pow_one _).symm
      _ ≤ X i ^ (10 * k) := pow_le_pow_right₀ hi (by omega)
      _ ≤ U i := Nat.le_ceil _
  refine ⟨hU, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRs ?_ ?_⟩
  · filter_upwards [hD, hU.eventually (eventually_ge_atTop (1 : ℝ))] with i hd hu
    exact div_nonneg (Real.log_nonneg hu) (Real.log_pos hd).le
  · filter_upwards [hD, hX.eventually (eventually_ge_atTop (2 : ℝ)),
      (Real.tendsto_log_atTop.comp hX).eventually
        (eventually_ge_atTop (((↑(10 * k : ℕ) : ℝ) + 1) * log 2))] with i hd hx hlarge
    exact div_le_div_of_nonneg_right (chain_ceiling_log_bound (X i) (10 * k) hx hlarge)
      (Real.log_pos hd).le

end Q484.Crystal.NeroFirstCopy
