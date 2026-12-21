import Q484.HeightComplex.ChartGrowth
import Q484.HeightComplex.PrincipalFW
import Q484.Scales.Simultaneous

namespace Q484.Height.MarkedProjection
open Filter Q484.Scales Q484.HeightComplex
variable {d : ℕ}
set_option maxHeartbeats 1600000

theorem chartCompact (f : (Fin d → ℂ) → ℂ) (hf : Continuous f) :
    ∀ᶠ m : ℕ in atTop, ∀ p, ‖p‖ ≤ 2 → ‖f p‖ ≤ smoothR m := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin d → ℂ) 2).exists_bound_of_continuousOn
    hf.continuousOn
  filter_upwards [smooth_top.eventually (eventually_ge_atTop C)] with m hm
  intro p hp
  exact (hC p (by simpa [Metric.mem_closedBall] using hp)).trans hm

theorem chartSeparated (σ : ℂ → ℂ) (hd : Differentiable ℂ σ)
    (simple : ∀ z, σ z = 0 → deriv σ z ≠ 0)
    (P : FW.Periods) (S : Finset ℂ) (z : (Fin d → ℂ) → ℂ) (hz : Continuous z)
    (q : ℂ) (cover : ∀ a, σ a = 0 → ∃ u ∈ S, ∃ k, a - q = u + FW.period P k) :
    ∀ᶠ m : ℕ in atTop, ∀ p, ‖p‖ ≤ 2 →
      FW.away P S (4*(smoothR m^50)⁻¹) (z p) →
      σ (z p + q) ≠ 0 ∧ ‖(σ (z p + q))⁻¹‖ ≤ smoothR m ^ 51 := by
  have hk := (isCompact_closedBall (0 : Fin d → ℂ) 2).image (hz.add (continuous_const (y := q)))
  obtain ⟨C,hC,hb⟩ := chart_simple_quotient _ hk (fun _ => 1) σ continuous_const hd
    (fun a _ => simple a)
  filter_upwards [smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop C)] with m hm hc
  intro p hp ha
  have he : 0 < (smoothR m^50)⁻¹ := inv_pos.mpr (pow_pos (smoothR_pos _) _)
  have hs (a : ℂ) (hn : σ a = 0) : (smoothR m^50)⁻¹ ≤ ‖z p + q - a‖ := by
    obtain ⟨u,hu,k,heq⟩ := cover a hn
    rw [show z p + q - a = z p - u - FW.period P k by linear_combination -heq]
    exact le_trans (by linarith : (smoothR m ^ 50)⁻¹ ≤ 4 * (smoothR m ^ 50)⁻¹) (ha u hu k)
  constructor
  · intro hn
    simpa using he.trans_le (hs _ hn)
  · have hx := hb (z p + q) ⟨p, by simpa [Metric.mem_closedBall] using hp, rfl⟩ _
      he (inv_le_one_of_one_le₀ (one_le_pow₀ hm)) hs
    rw [one_div, div_inv_eq_mul] at hx
    exact hx.trans (by rw [pow_succ (smoothR m) 50, mul_comm]; exact
      mul_le_mul_of_nonneg_left hc (pow_nonneg (smoothR_pos _).le _))

theorem chartWeight {p v : ℕ} (hp : 1 ≤ p) (hv : 154 ≤ v) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ smoothR m ^ 154 ∧ smoothR m ^ 154 ≤ (m:ℝ)^p ∧
      smoothR m ^ 154 ≤ smoothR m ^ v := by
  have ho := exp_little (F := smoothR) (G := fun m : ℕ => (m:ℝ))
    (Eventually.of_forall smoothR_pos) tendsto_natCast_atTop_atTop smooth_log_nat
    ((154:ℕ):ℝ) (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 1),
    ho.def (show (0:ℝ)<1 by norm_num)] with m hm hr he
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm1
  have hs : smoothR m ^ 154 ≤ (m:ℝ) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_pos (pow_pos (smoothR_pos m) _), abs_of_pos hm0, one_mul] using he
  exact ⟨one_le_pow₀ hr, hs.trans (by simpa using pow_le_pow_right₀ hm1 hp),
    pow_le_pow_right₀ hr hv⟩

theorem chartProduct {R : ℝ} (hr : 1 ≤ R) {u a b c : ℂ} (hu : ‖u‖ ≤ R)
    (ha : ‖a‖ ≤ R ^ 51) (hb : ‖b‖ ≤ R ^ 51) (hc : ‖c‖ ≤ R ^ 51) :
    ‖u * a * b * c‖ ≤ R ^ 154 := by
  have h := zero_lt_one.trans_le hr
  simp only [norm_mul]
  calc
    _ ≤ R * R^51 * R^51 * R^51 := by gcongr
    _ = _ := by ring

end Q484.Height.MarkedProjection
