import Q484.Scales.TensorScale

namespace Q484.Scales
open Filter Asymptotics
open scoped Topology
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

private theorem u5TailExponent (u v x : ℝ) (hu : 1024 ≤ u) (hv : u ≤ v)
    (hx : v*u ≤ x) :
    Real.log 2 * (2*u+1) + -x/2 ≤ -u + Real.log 2 * (-v) := by
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*u+1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ v by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ v by linarith)
  linarith only [hu,hv,hx,h₁,h₂,h₃]

private theorem u5TailBound (U : ℕ) (x : ℝ) (hu : 1024 ≤ U)
    (hx : 0 ≤ x) (hpow : (U:ℝ)^1203 ≤ x^3) :
    (2:ℝ)^(2*U+1) * Real.exp (-x/2) ≤
      Real.exp (-(U:ℝ)) * (2:ℝ)^(-((U:ℝ)^400)) := by
  have h : (1024:ℝ) ≤ U := by exact_mod_cast hu
  have hv : (U:ℝ) ≤ (U:ℝ)^400 :=
    (pow_one (U:ℝ)).symm.le.trans (pow_le_pow_right₀ (by linarith) (by decide))
  have hb : (U:ℝ)^400 * U ≤ x := by
    rw [← pow_succ]
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hx
    rw [← pow_mul]
    exact hpow
  have hp : (0:ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast (2:ℝ) (2*U+1), Real.rpow_def_of_pos hp,
    Real.rpow_def_of_pos hp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  exact u5TailExponent _ _ _ h hv hb

theorem PaperScale.u5_tail_little_o {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) :
    (fun i => (2:ℝ)^(2*auxU k (m i)+1) * Real.exp (-(gridY (m i))/2))
      =o[atTop] (fun i => (2:ℝ)^(-((auxU k (m i):ℝ)^400))) := by
  have hk' : 0 < k := by omega
  have ht : Tendsto (fun i => (auxU k (m i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((U_top hk').comp h.m_top)
  have decay : Tendsto (fun i => Real.exp (-(auxU k (m i):ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [h.grid_scales hk', decay.eventually_le_const hε] with i scales small
  obtain ⟨hu,hx,_,_,_,_,hpow⟩ := scales
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact (u5TailBound _ _ hu hx hpow).trans (mul_le_mul_of_nonneg_right small (by positivity))

#print axioms PaperScale.u5_tail_little_o
end Q484.Scales
