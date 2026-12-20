import Q484.Scales.Simultaneous

namespace Q484.Height
open Q484.Scales Filter
set_option maxHeartbeats 2500000

theorem family_chart_eventually (b p c N : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      let C := max p (max c 3)
      let M := ⌈(m:ℝ)*smoothR m^(b+2)⌉₊
      ∀ (d : ℕ) (W : ℝ), d ≤ c * M → W ≤ (m:ℝ)^p →
        1 ≤ m ∧ 1 ≤ M ∧ W ≤ (2*(m:ℝ))^C ∧ d ≤ C*M ∧
        (d:ℝ)+1 ≤ (2*(m:ℝ))^C ∧ 1 ≤ Real.log (2*(m:ℝ)) ∧
        (C:ℝ)*(C+(N:ℝ))+3 ≤ Real.log 2 * Real.log (2*(m:ℝ)) := by
  let C := max p (max c 3)
  have ht : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := exp_little (F := smoothR) (G := fun m : ℕ => (m:ℝ))
    (Eventually.of_forall smoothR_pos) tendsto_natCast_atTop_atTop smooth_log_nat
    ((b+2:ℕ):ℝ) (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop c,
    ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (((C:ℝ)*(C+(N:ℝ))+3) / Real.log 2)),
    ho.def (show (0:ℝ)<1 by norm_num)] with m hm hcm hl hlarge hr
  intro C' M d W hd hw
  have hmp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0:ℝ) < m := by linarith
  have hrp := smoothR_pos m
  have hs : smoothR m^(b+2) ≤ (m:ℝ) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_pos (pow_pos hrp _), abs_of_pos hpos, one_mul] using hr
  have hM : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM' : (M:ℝ) ≤ 2*(m:ℝ)^2 := by
    have he : (M:ℝ) < (m:ℝ)*smoothR m^(b+2)+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs hpos.le]
  have hlog : Real.log (m:ℝ) ≤ Real.log (2*(m:ℝ)) := Real.log_le_log hpos (by linarith)
  refine ⟨hm,hM,hw.trans ?_,Nat.le_trans hd (Nat.mul_le_mul_right M ?_),?_,hl.trans hlog,?_⟩
  · exact (pow_le_pow_left₀ hpos.le (by linarith : (m:ℝ) ≤ 2*m) p).trans
      (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · have hdc : (d:ℝ) ≤ (c:ℝ)*M := by exact_mod_cast hd
    have hc : (c:ℝ) ≤ m := by exact_mod_cast hcm
    calc
      _ ≤ (m:ℝ)*(2*(m:ℝ)^2)+1 :=
        add_le_add (hdc.trans (mul_le_mul hc hM' (by positivity) (by positivity))) le_rfl
      _ ≤ (2*(m:ℝ))^3 := by linarith [show 1 ≤ (m:ℝ)^3 from one_le_pow₀ hmp]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact (div_le_iff₀' h₂).mp (hlarge.trans hlog)

end Q484.Height
