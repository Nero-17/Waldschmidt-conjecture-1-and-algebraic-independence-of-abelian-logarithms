import Q484.JointCrystal.ManyPairSymbolicPrice
namespace Q484.JointCrystal
open Q484.Scales Filter
set_option maxHeartbeats 2200000

theorem manyPairSymbolicScale {m D : ℕ → ℕ} (paper : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a c r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : c+135 ≤ r)
    (e E : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let T := precision a (m i) (D i)*R^c
    let W := precision a (m i) (D i)*R^r
    ∀ (J d L : ℕ), (J:ℝ) ≤ T → (d:ℝ) ≤ T → L ≤ 2^(auxU k (m i)) →
      ((J*E:ℕ):ℝ) ≤ W ∧
      (L:ℝ) * (A^J * ((1+C*((d+J*e:ℕ):ℝ))^J * Real.exp T *
        (max (Real.exp (R^132)) 1)^(d+J*e))) ≤ (2:ℝ)^W := by
  filter_upwards [paper.precision_square a (c+1),paper.m_top.eventually (grid_size hk 3),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (5+(e:ℝ)+E)),
    (tendsto_natCast_atTop_atTop.comp paper.m_top).eventually (eventually_ge_atTop (1+A+C)),
    paper.D_top.eventually (eventually_ge_atTop 1),
    (paper.U_R k 1 zero_lt_one).def (show (0:ℝ) < 1 by norm_num)] with i hs hg hR hm hD hu
  intro R T W J d L hj hd hl
  change 5+(e:ℝ)+E ≤ R at hR
  change 1+A+C ≤ (m i:ℝ) at hm
  have hr5 : 5 ≤ R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hm1 : 1 ≤ (m i:ℝ) := by linarith
  have hp : 1 ≤ precision a (m i) (D i) := one_le_mul_of_one_le_of_one_le hm1
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hr1 hc)
  have ht0 := zero_le_one.trans ht
  have hu' : (auxU k (m i):ℝ) ≤ R := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,one_mul,
      abs_of_pos (smoothR_pos _)] using hu
  have hg' : (m i:ℝ)^3 ≤ (2:ℝ)^R := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu')
    rw [Real.rpow_natCast]
    exact_mod_cast hg
  have hs' : T*R ≤ (m i:ℝ)^2 := by
    simpa only [T,R,Real.rpow_add (smoothR_pos _),Real.rpow_one,mul_assoc] using hs
  have hde : ((d+J*e:ℕ):ℝ) ≤ T*R := by
    push_cast
    calc
      _ ≤ T+T*e := by gcongr
      _ = T*(1+e) := by ring
      _ ≤ T*R := mul_le_mul_of_nonneg_left (by linarith) ht0
  have hw : T*R^135 ≤ W := by
    have h := Real.rpow_le_rpow_of_exponent_le hr1 hr
    rw [Real.rpow_add hr0,Real.rpow_ofNat] at h
    exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans hp))
  constructor
  · rw [Nat.cast_mul]
    refine (mul_le_mul hj ?_ (by positivity) ht0).trans hw
    exact (show (E:ℝ) ≤ R by linarith).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hr1 (by decide : 1 ≤ 135))
  · refine (manyPairSymbolicPrice hr5 ht hj hde (Nat.cast_nonneg L) hA
      (show 0 ≤ 1+C*((d+J*e:ℕ):ℝ) by positivity) ?_ ?_ ?_).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw)
    · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu')
      rw [Real.rpow_natCast]
      exact_mod_cast hl
    · exact (show A ≤ (m i:ℝ) by linarith).trans ((by
        simpa only [pow_one] using pow_le_pow_right₀ hm1 (by decide : 1 ≤ 3) :
          (m i:ℝ) ≤ (m i:ℝ)^3).trans hg')
    · refine le_trans ?_ hg'
      have h1 : 1 ≤ (m i:ℝ)^2 := one_le_pow₀ hm1
      have h2 := mul_le_mul_of_nonneg_left (hde.trans hs') hC
      have h3 := mul_le_mul_of_nonneg_right hm (show 0 ≤ (m i:ℝ)^2 by positivity)
      linarith only [h1,h2,h3,mul_nonneg hA (show 0 ≤ (m i:ℝ)^2 by positivity)]

#print axioms manyPairSymbolicScale
end Q484.JointCrystal
