import Q484.SignedFull.ScaledPool
import Q484.Scales.Negligible
import Q484.Stopping.Groups

namespace Q484.Signed
open Filter Q484.Scales

noncomputable def scaledR (b : ℕ) (j : ℕ → ℕ) (ρ : ℝ) (t : ℕ) :=
  ⌊ρ * (count b t (j t) : ℝ)⌋₊

noncomputable def scaledX (b : ℕ) (j : ℕ → ℕ) (t : ℕ) : ℝ :=
  1 / (2 * (window b t (j t) : ℝ))

theorem scaled_lower {b : ℕ} {j : ℕ → ℕ} {ρ r : ℝ} (hb : 0 < b) (hr : r < ρ) :
    ∀ᶠ t in atTop, r * (count b t (j t) : ℝ) < (scaledR b j ρ t : ℝ) := by
  have ht : Tendsto (fun t => count b t (j t)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with t h
    simpa [count] using Nat.pow_le_pow_right h (show 1 ≤ step b (j t) from step_pos hb _)
  have ht' : Tendsto (fun t => (count b t (j t) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [ht'.eventually (eventually_ge_atTop (1 / (ρ-r)))] with t h
  have h' := (div_le_iff₀ (sub_pos.mpr hr)).mp h
  unfold scaledR
  linarith [Nat.lt_floor_add_one (ρ * (count b t (j t) : ℝ))]

theorem scaled_budget {b d : ℕ} {j : ℕ → ℕ} {ρ a : ℝ}
    (hb : 0 < b) (hj : ∀ᶠ t in atTop, j t < d)
    (hρ : 0 < ρ) (hρa : ρ < a / 2) :
    Tendsto (fun t => window b t (j t)) atTop atTop ∧
    Tendsto (fun t => (degree b t (j t) : ℝ)) atTop atTop ∧
    (∀ᶠ t in atTop, 0 < scaledR b j ρ t ∧ 0 < window b t (j t) ∧
      ∀ p ∈ scaledPool b j t, window b t (j t) ≤ p) ∧
    (∀ᶠ t in atTop, 8 * (scaledR b j ρ t * 1) ≤ (scaledPool b j t).card ∧
      (∀ p ∈ scaledPool b j t, scaledX b j t ≤ 1 / (p : ℝ)) ∧
      0 ≤ scaledX b j t ∧ scaledX b j t ≤ 1 ∧
      scaledX b j t ≤ ((1 : ℕ) : ℝ) * scaledX b j t ∧
      1 * (degree b t (j t) : ℝ) ^ (-a / 2) ≤ (scaledX b j t / 2) ^ (scaledR b j ρ t)) := by
  have hy := window_top_stages hb hj
  have hD := degree_top_stages hb hj
  refine ⟨hy,tendsto_natCast_atTop_atTop.comp hD,?_,?_⟩
  · filter_upwards [scaled_lower (j := j) hb hρ,hy.eventually (eventually_ge_atTop 1)] with t h ht
    rw [zero_mul] at h
    exact ⟨by exact_mod_cast h,ht,fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le⟩
  have hlog : Tendsto (fun t => Real.log (window b t (j t) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hy)
  filter_upwards [exceptional_budget hb hj (show (0 : ℝ) < 1 by norm_num)
    (show 0 < 8 * ρ by positivity), hy.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (ρ * Real.log 4 / (a/2-ρ)))] with t hcard ht h
  have hw : 1 ≤ (window b t (j t) : ℝ) := by exact_mod_cast ht
  have hw' : (0 : ℝ) < window b t (j t) := by linarith
  have hx : 0 < scaledX b j t := by unfold scaledX; positivity
  have hr : (scaledR b j ρ t : ℝ) ≤ ρ * (count b t (j t) : ℝ) := Nat.floor_le (by positivity)
  refine ⟨?_,?_,hx.le,?_,by simp,?_⟩
  · rw [mul_one]
    rw [one_mul] at hcard
    change _ ≤ ((scaledPool b j t).card : ℝ) at hcard
    have bound : 8 * (scaledR b j ρ t : ℝ) ≤ ((scaledPool b j t).card : ℝ) := by linarith
    exact_mod_cast bound
  · intro p hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega))
    exact_mod_cast hu
  · exact div_le_self (by norm_num) (by linarith)
  · rw [one_mul]
    have hd : 0 < (degree b t (j t) : ℝ) := by unfold degree; push_cast; positivity
    apply Q484.Stopping.group_log_budget _ hd hx
    have h₁ := (div_le_iff₀ (sub_pos.mpr hρa)).mp h
    have h₂ : ρ * (Real.log 4 + Real.log (window b t (j t) : ℝ)) ≤
        a/2 * Real.log (window b t (j t) : ℝ) := by linarith
    rw [show 2 / scaledX b j t = 4 * (window b t (j t) : ℝ) by
      unfold scaledX; rw [div_div_eq_mul_div]; ring, Real.log_mul (by norm_num) hw'.ne']
    unfold degree
    rw [Nat.cast_pow, Real.log_pow]
    have hn := add_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)) (Real.log_nonneg hw)
    linarith [mul_le_mul_of_nonneg_right hr hn,
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (count b t (j t)))]

end Q484.Signed
