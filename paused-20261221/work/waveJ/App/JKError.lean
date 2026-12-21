import JAppRho

open Filter Real
open scoped Topology

namespace Q484.Crystal.NeroFirstCopy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem chain_error_from_rounding {ι : Type*} {l : Filter ι}
    (U D E Y : ι → ℝ) (b q : ι → ℕ) (a : ℝ)
    (hU : Tendsto U l atTop)
    (hE : ∀ᶠ i in l, 0 ≤ E i ∧ E i ≤ (2 : ℝ) ^ (-(U i ^ 350)))
    (hY : ∀ᶠ i in l, 1 ≤ Y i)
    (hb : ∀ᶠ i in l, (b i : ℝ) / (b i + (q i : ℝ)) ≤ D i ^ (-a / 2))
    (hround : Tendsto (fun i => (2 : ℝ) ^ (-(U i ^ 350)) * U i ^ 101) l (𝓝 0))
    (hscale : Tendsto (fun i => D i ^ (-a / 2) * U i ^ 101) l (𝓝 0)) :
    let ρ := fun i => log (1 + 3 * (E i / Y i)) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    Tendsto (fun i => ρ i * U i ^ 101) l (𝓝 0) ∧
      ∀ᶠ i in l, ρ i ≤ 2 / 3 := by
  intro ρ
  suffices h : Tendsto (fun i => ρ i * U i ^ 101) l (𝓝 0) from
    ⟨h, chain_rho_eventually_le_two_thirds ρ U hU h⟩
  have top := (hround.const_mul (3 / log 2)).add hscale
  rw [mul_zero, zero_add] at top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top ?_ ?_
  · filter_upwards [hE, hY, hU.eventually (eventually_ge_atTop (0 : ℝ))] with i he hy hu
    have hy' : 0 < Y i := by linarith
    have he' := he.1
    have hlog := Real.log_nonneg (show 1 ≤ 1 + 3 * (E i / Y i) by
      exact le_add_of_nonneg_right (by positivity))
    dsimp [ρ]
    positivity
  · filter_upwards [hE, hY, hb, hU.eventually (eventually_ge_atTop (0 : ℝ))] with i he hy hbi hu
    have hy' : 0 < Y i := by linarith
    have he' := he.1
    have hdiv : E i / Y i ≤ (2 : ℝ) ^ (-(U i ^ 350)) :=
      (div_le_self he' hy).trans he.2
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * (E i / Y i) by positivity)
    have hl : log (1 + 3 * (E i / Y i)) / log 2 ≤
        3 / log 2 * (2 : ℝ) ^ (-(U i ^ 350)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))
    dsimp [ρ]
    exact (mul_le_mul_of_nonneg_right (add_le_add hl hbi) (pow_nonneg hu 101)).trans
      (by apply le_of_eq; ring)

end Q484.Crystal.NeroFirstCopy
