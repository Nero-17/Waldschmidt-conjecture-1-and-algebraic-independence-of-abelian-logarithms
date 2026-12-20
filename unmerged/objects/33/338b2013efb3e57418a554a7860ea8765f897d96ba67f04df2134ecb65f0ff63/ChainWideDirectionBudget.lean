import Q484.SingleCrystal.ChainWideOrder
import Q484.Scales.Simultaneous
import Q484.FourierCut.GridPhysical

namespace Q484.Height
open Q484.Scales Q484.FourierCut Filter
set_option maxHeartbeats 1200000

theorem hpWideDirectionsBudget (k : ℕ) {l d : ℕ} (M : Fin l → Matrix (Fin d) (Fin d) ℂ)
    (v p : ℕ) (hp : 2 ≤ p) :
    ∀ᶠ m : ℕ in atTop, ∀ ρ : ℝ, (smoothR m^v)⁻¹ ≤ ρ →
      ∃ C V : ℝ, 1 ≤ C ∧ C ≤ (m:ℝ)^p ∧ 2*Real.pi ≤ C ∧
      (∀ r i, (∑ j, ‖symbolDirections (M r) i j‖)*(2*Real.pi) ≤ C) ∧
      1 ≤ V ∧ V ≤ (m:ℝ)^p ∧
      ∀ r i, ((wideJet k m):ℝ)*‖symbolDirections (M r) i‖ ≤ ρ*V := by
  have hsum : ∀ᶠ m : ℕ in atTop, ∀ r i,
      (∑ j, ‖symbolDirections (M r) i j‖)*(2*Real.pi) ≤ (m:ℝ) :=
    eventually_all.mpr fun r => eventually_all.mpr fun i =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hdir : ∀ᶠ m : ℕ in atTop, ∀ r i,
      2*‖symbolDirections (M r) i‖ ≤ smoothR m :=
    eventually_all.mpr fun r => eventually_all.mpr fun i =>
      smooth_top.eventually (eventually_ge_atTop _)
  have ho := exp_little (F := smoothR) (G := fun m : ℕ => (m:ℝ))
    (Eventually.of_forall smoothR_pos) tendsto_natCast_atTop_atTop smooth_log_nat
    (((k+66)+1+v:ℕ):ℝ) (show (0:ℝ)<1 by norm_num)
  filter_upwards [Q484.PositiveSection.letterJetPower (k+65) (k+66) le_rfl, eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*Real.pi)),
    hsum, hdir, ho.def (show (0:ℝ)<1 by norm_num)] with m hj0 hm hr hpi hs hd he
  intro ρ hρ
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hr0 := smoothR_pos m
  have hpow : (m:ℝ) ≤ (m:ℝ)^p := by
    simpa only [pow_one] using pow_le_pow_right₀ hm1 (by omega : 1 ≤ p)
  have hsmall : smoothR m^((k+66)+1+v) ≤ (m:ℝ) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_pos (pow_pos hr0 _), abs_of_pos hm0, one_mul] using he
  refine ⟨(m:ℝ)^p,(m:ℝ)^p,one_le_pow₀ hm1,le_rfl,le_trans hpi hpow,
    fun r i => (hs r i).trans hpow,one_le_pow₀ hm1,le_rfl,?_⟩
  intro r i
  have hj : ((wideJet k m):ℝ) ≤ 2*((m:ℝ)*smoothR m^(k+66)) := by
    exact hj0.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hρ (pow_nonneg hm0.le p))
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hr0 v)]
  calc
    _ ≤ 2*((m:ℝ)*smoothR m^(k+66))*‖symbolDirections (M r) i‖*smoothR m^v := by gcongr
    _ = (m:ℝ)*smoothR m^(k+66)*(2*‖symbolDirections (M r) i‖)*smoothR m^v := by ring
    _ ≤ (m:ℝ)*smoothR m^(k+66)*smoothR m*smoothR m^v := by gcongr; exact hd r i
    _ = (m:ℝ)*smoothR m^((k+66)+1+v) := by rw [pow_add (smoothR m) (k+66+1) v, pow_succ (smoothR m) (k+66)]; ring
    _ ≤ (m:ℝ)*(m:ℝ) := mul_le_mul_of_nonneg_left hsmall hm0.le
    _ ≤ (m:ℝ)^p := by rw [← sq]; exact pow_le_pow_right₀ hm1 hp

theorem hpWideDirectionBudget (k : ℕ) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (v p : ℕ) (hp : 2 ≤ p) :
    ∀ᶠ m : ℕ in atTop, ∀ ρ : ℝ, (smoothR m^v)⁻¹ ≤ ρ →
      ∃ C V : ℝ, 1 ≤ C ∧ C ≤ (m:ℝ)^p ∧ 2*Real.pi ≤ C ∧
      (∀ i, (∑ j, ‖symbolDirections M i j‖)*(2*Real.pi) ≤ C) ∧
      1 ≤ V ∧ V ≤ (m:ℝ)^p ∧
      ∀ i, ((wideJet k m):ℝ)*‖symbolDirections M i‖ ≤ ρ*V := by
  filter_upwards [hpWideDirectionsBudget k (fun _ : Fin 1 => M) v p hp] with m h
  intro ρ hρ
  obtain ⟨C,V,hc,hc',hpi,hs,hv,hv',hd⟩ := h ρ hρ
  exact ⟨C,V,hc,hc',hpi,hs 0,hv,hv',hd 0⟩

end Q484.Height
