import Q484.SignedFull.EtaJointCost

namespace Q484.HeightGrid
open Q484.Scales Filter Real

theorem retainedSideBound {R P x : ℝ} (hr : 8 ≤ R) (hp : 1 ≤ P) (hx : 0 ≤ x) :
    (((3 * (⌈P * R^x⌉₊ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ P*R^(x+41)) := by
  have hr₀ : 0 < R := by linarith
  have hR : 1 ≤ R := by linarith
  have hP : 1 ≤ P * R^x := one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hR hx)
  have hceil : (⌈P * R^x⌉₊:ℝ) ≤ 2 * (P * R^x) := by
    linarith only [hP,Nat.ceil_lt_add_one (show 0 ≤ P * R^x from zero_le_one.trans hP)]
  have hfloor : (⌊R⌋₊:ℝ) ^ 40 ≤ R ^ 40 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr₀.le) _
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 3 * (2 * (P * R^x) * R^40) := by gcongr
    _ = 6 * (P * R^x * R^40) := by ring
    _ ≤ R * (P * R^x * R^40) := mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (zero_le_one.trans hP) (by positivity))
    _ = _ := by
      rw [Real.rpow_add hr₀, show (41:ℝ) = ((41:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      ring

theorem retainedSideActual {seq D : ℕ → ℕ} (h : PaperScale seq D)
    {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    ∀ᶠ i in atTop,
    let R := smoothR (seq i)
    let P := precision a (seq i) (D i)
    (((3 * (⌈P * R^x⌉₊ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ P*R^(x+41)) := by
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 8),
    h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1)] with i hr hm hd
  exact retainedSideBound hr (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm : 1 ≤ (seq i:ℝ))
    (Real.one_le_rpow (by exact_mod_cast hd : 1 ≤ (D i:ℝ)) (by positivity : (0:ℝ) ≤ 2*a))) hx

end Q484.HeightGrid
