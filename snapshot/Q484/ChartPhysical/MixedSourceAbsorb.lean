import Q484.ChartFull.Rate

namespace Q484.ChartPhysical
open Q484.Scales Filter

theorem mixedSourceAbsorb {m D : ℕ → ℕ} (h : PaperScale m D)
    (L : ℝ) (hL : 1 ≤ L) (T : ℝ) (d : ℕ) (ht : T ≤ d) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈(m j : ℝ) * R ^ ((d+1:ℕ):ℝ)⌉₊
      (1/2 : ℝ)^(M/2) * Real.exp (L * m j) ≤ (1/2 : ℝ)^⌈(m j:ℝ)*R^T⌉₊ := by
  let a := ⌈L / Real.log 2⌉₊
  have ha : L ≤ (a : ℝ) * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop (2*(a:ℝ)+4)),
    h.m_top.eventually (eventually_ge_atTop 1)] with j hr hm
  intro R M
  have hR : 2*(a:ℝ)+4 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hm1 : (1:ℝ) ≤ m j := by exact_mod_cast hm
  have hx : 1 ≤ (m j:ℝ)*R^d := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1)
  have ht' : R^T ≤ R^d := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hr1 ht
  have hc : (⌈(m j:ℝ)*R^T⌉₊:ℝ) ≤ 2*(m j:ℝ)*R^d := by
    have hr0 := zero_le_one.trans hr1
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (m j:ℝ)*R^T by positivity),
      mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (m j))]
  have hM : 2*(m j*a + ⌈(m j:ℝ)*R^T⌉₊) ≤ M := by
    have hb : (2:ℝ)*((m j:ℝ)*a + ⌈(m j:ℝ)*R^T⌉₊) ≤ (M:ℝ) := by
      refine le_trans ?_ (Nat.le_ceil ((m j:ℝ)*R^((d+1:ℕ):ℝ)))
      rw [Real.rpow_natCast,pow_succ]
      have hm' : (m j:ℝ) ≤ (m j:ℝ)*R^d :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hr1)
      linarith [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) a),
        mul_le_mul_of_nonneg_left hR (zero_le_one.trans hx)]
    exact_mod_cast hb
  have he : Real.exp (L * m j) ≤ (2:ℝ)^(m j*a) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp,
      Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (m j))]
  refine (mul_le_mul (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show m j*a + ⌈(m j:ℝ)*R^T⌉₊ ≤ M/2 by omega)) he
      (Real.exp_pos _).le (by positivity)).trans ?_
  rw [pow_add, mul_right_comm, ← mul_pow]
  norm_num

end Q484.ChartPhysical
