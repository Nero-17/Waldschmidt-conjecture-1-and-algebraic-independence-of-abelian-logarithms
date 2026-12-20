import Q484.Scales.Paper

namespace Q484.MixedSlots
open Q484.Main Q484.Scales Filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem threeShiftSpacingN6 {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ i in atTop, let R := smoothR (m i)
      let p := ⌈R^31⌉₊
      let N := (m i)^k
      ∀ b : ℝ, 63 ≤ b →
        2*C*R^(-b)*(N:ℝ)+2 < (N:ℝ)/(p:ℝ)^2 ∧
        (2*(C*R^(-b)*(N:ℝ))+1)*((p^2:ℕ):ℝ) ≤ (N:ℝ) := by
  have he := exp_little (F := fun i => smoothR (m i)) (G := fun i => (m i:ℝ))
    (Eventually.of_forall fun _ => smoothR_pos _)
    (tendsto_natCast_atTop_atTop.comp h.m_top) (h.log_R.trans h.log_D)
    ((63:ℕ):ℝ) (show 0 < (k:ℝ) by positivity)
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_gt_atTop (8*C+8)),
    he.def (show (0:ℝ) < 1 by norm_num)] with i hr he'
  simp only [Real.rpow_natCast, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (pow_nonneg (smoothR_pos (m i)).le 63),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (m i) : (0:ℝ) ≤ _) k)] at he'
  intro R p N b hb
  change 8*C+8 < R at hr
  have hR : 1 < R := by linarith
  have h0 : 0 < R := by linarith
  have hn : R^63 ≤ (N:ℝ) := by rw [show N = (m i)^k from rfl,Nat.cast_pow]; exact he'
  have hn0 : 0 < (N:ℝ) := lt_of_lt_of_le (pow_pos h0 _) hn
  have h1 : 1 ≤ R^31 := one_le_pow₀ hR.le
  have hp : 0 < (p:ℝ) := lt_of_lt_of_le zero_lt_one (h1.trans (Nat.le_ceil _))
  have hu : (p:ℝ) ≤ 2*R^31 := by
    have ht : (p:ℝ) < R^31+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hw : (p:ℝ)^2 ≤ 4*R^62 := by
    exact (pow_le_pow_left₀ hp.le hu 2).trans_eq (by ring)
  have hx : R^(-b)*R^63 ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR.le (by norm_num; linarith)
  have ha : (2*C*R^(-b)*(N:ℝ)+2)*R^63 ≤ (2*C+2)*(N:ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*C*(N:ℝ) from mul_nonneg (mul_nonneg (by norm_num) hc) hn0.le)
    linarith only [ht,hn]
  have H : (2*C*R^(-b)*(N:ℝ)+2)*(p:ℝ)^2 < (N:ℝ) := by
    refine lt_of_mul_lt_mul_right ?_ (show (0:ℝ) ≤ R^63 from pow_nonneg h0.le 63)
    calc
      _ = ((2*C*R^(-b)*(N:ℝ)+2)*R^63)*(p:ℝ)^2 := by ring
      _ ≤ ((2*C+2)*(N:ℝ))*(4*R^62) := mul_le_mul ha hw (sq_nonneg _) (by positivity)
      _ = (8*C+8)*((N:ℝ)*R^62) := by ring
      _ < R*((N:ℝ)*R^62) := mul_lt_mul_of_pos_right hr (by positivity)
      _ = (N:ℝ)*R^63 := by ring
  refine ⟨(lt_div_iff₀ (pow_pos hp 2)).mpr H,?_⟩
  rw [Nat.cast_pow]
  linarith only [H,sq_nonneg (p:ℝ)]

#print axioms threeShiftSpacingN6
end Q484.MixedSlots


