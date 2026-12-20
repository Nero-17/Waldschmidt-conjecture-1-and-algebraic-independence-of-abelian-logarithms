import Q484.SingleCrystal.ChainPowerCount
namespace Q484.JointCrystal
open Filter Q484.Scales
set_option maxHeartbeats 2500000
theorem curve_power_window {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 < ε) (C : ℕ) :
    ∃ B : ℕ, ∀ᶠ i in atTop, ∃ z : ℕ, C ≤ z ∧ ⌈smoothR (m i)^31⌉₊^2 ≤ z ∧
      z^4 ≤ m i ^ k ∧ ((z:ℝ)^4 ≤ ((m i ^ k : ℕ):ℝ)^ε) ∧ m i ^ k ≤ z^B := by
  let a := min 1 ε / 4
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt (1/a)
  have hab : 1 ≤ a*b := by rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hb).le
  have top : Tendsto (fun i => (m i:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp scale.m_top)
  have small := (scale.R_D 62 (by norm_num : (0:ℝ)<1)).trans (scale.D_m 1 ha)
  refine ⟨2*(b*k),?_⟩
  filter_upwards [top.eventually (eventually_ge_atTop (max (C:ℝ) 4)),
    scale.m_top.eventually (eventually_ge_atTop 1), small.def (by norm_num : (0:ℝ)<1/4)] with i hi hi1 hr
  let z := ⌊(m i:ℝ)^a⌋₊
  have hz : (z:ℝ) ≤ (m i:ℝ)^a := Nat.floor_le (by positivity)
  have h1 : (1:ℝ) ≤ m i := by exact_mod_cast hi1
  have hk' : (m i:ℝ) ≤ ((m i ^ k : ℕ):ℝ) := by
    exact_mod_cast (show m i ≤ m i ^ k by simpa using Nat.pow_le_pow_right hi1 hk)
  have h4 : (z:ℝ)^4 ≤ (m i:ℝ)^(a*4) := by
    rw [Real.rpow_mul (by positivity),Real.rpow_ofNat]
    exact pow_le_pow_left₀ (by positivity) hz _
  refine ⟨z,Nat.le_floor (le_trans (le_max_left _ _) hi),?_,?_,?_,?_⟩
  · apply Nat.le_floor
    have hR : 1 ≤ smoothR (m i) := Real.one_le_rpow (by norm_num) (sq_nonneg _)
    have hh := Nat.ceil_lt_add_one (show 0 ≤ smoothR (m i)^31 by positivity)
    have hv : (⌈smoothR (m i)^31⌉₊:ℝ) ≤ 2*smoothR (m i)^31 := by linarith [one_le_pow₀ (n:=31) hR]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
      show (62:ℝ) = ((62:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hr
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hv 2).trans ?_
    rw [mul_pow,← pow_mul]
    norm_num
    linarith
  · have h : (z:ℝ)^4 ≤ ((m i ^ k : ℕ):ℝ) := h4.trans ((Real.rpow_le_rpow_of_exponent_le h1
      (show a*4 ≤ 1 by unfold a; linarith [min_le_left (1:ℝ) ε])).trans (by rw [Real.rpow_one]; exact hk'))
    exact_mod_cast h
  · exact h4.trans ((Real.rpow_le_rpow_of_exponent_le h1
      (show a*4 ≤ ε by unfold a; linarith [min_le_right (1:ℝ) ε])).trans
        (Real.rpow_le_rpow (by positivity) hk' he.le))
  · have hz2 : (m i:ℝ)^a ≤ (z:ℝ)^2 := by
      have h := Nat.lt_floor_add_one ((m i:ℝ)^a)
      have ht : (4:ℝ) ≤ (m i:ℝ)^a := le_trans (le_max_right _ _) hi
      change (m i:ℝ)^a < (z:ℝ)+1 at h
      nlinarith
    have hm : (m i:ℝ) ≤ ((z:ℝ)^2)^b := by
      have h := Real.rpow_le_rpow_of_exponent_le h1 hab
      rw [Real.rpow_one,Real.rpow_mul (by positivity),Real.rpow_natCast] at h
      exact h.trans (pow_le_pow_left₀ (by positivity) hz2 _)
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by exact_mod_cast hm) _
#print axioms curve_power_window
end Q484.JointCrystal
