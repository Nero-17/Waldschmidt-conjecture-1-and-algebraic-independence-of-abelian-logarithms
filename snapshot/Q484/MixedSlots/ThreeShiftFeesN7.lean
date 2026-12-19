import Q484.Scales.Paper

namespace Q484.MixedSlots
open Real
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem threeShiftFeeBoundN7 {n c : ℕ} {T B H b Z : ℝ}
    (ht : 2 ≤ T) (hn : (n:ℝ)+1 ≤ T) (hc : (c:ℝ) ≤ T)
    (hb : 1 ≤ B) (hH : H ≤ B) (hball : b ≤ B) (hz : 16 * B * T^3 ≤ Z) :
    1 ≤ Z ∧ b + n * H ≤ (Z-1)*Real.log 2 ∧
    1 + c * (((n:ℝ)+1)^c * (((n:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
    Real.log ((n.factorial:ℝ)^c) / Real.log 2 ≤ Z := by
  have ht1 : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hb0 : 0 < B := by linarith
  have h3 : T ≤ T^3 := by simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 3 by decide)
  have h2 : T^2 ≤ T^3 := pow_le_pow_right₀ ht1 (by decide)
  have hbt : T^3 ≤ B*T^3 := le_mul_of_one_le_left (by positivity) hb
  have hZ : 1 ≤ Z := by linarith
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl' : 0 < Real.log 2 := by linarith
  have hlog : 8*T^3 ≤ Z*Real.log 2 := by
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ Z by linarith)]
  refine ⟨hZ, ?_, ?_, ?_⟩
  · calc
      _ ≤ B + n * B := add_le_add hball (mul_le_mul_of_nonneg_left hH (by positivity))
      _ = B*((n:ℝ)+1) := by ring
      _ ≤ B*T^3 := mul_le_mul_of_nonneg_left (hn.trans h3) hb0.le
      _ ≤ (Z-1)*Real.log 2 := by
        linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hZ)]
  · let x := ((n:ℝ)+1)^c
    have hx : 1 ≤ x := one_le_pow₀ (by simp)
    have hx0 : 0 < x := by linarith
    have hxlog : Real.log x ≤ T^2 := by
      dsimp [x]
      rw [Real.log_pow, sq]
      exact mul_le_mul_of_nonneg_left
        (show Real.log ((n:ℝ)+1) ≤ T by
          linarith [Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)])
        (Nat.cast_nonneg c) |>.trans (mul_le_mul_of_nonneg_right hc ht0.le)
    calc
      _ ≤ 1 + T * (x * (x + x)) := by
        change 1 + (c:ℝ) * (x * (x + 1)) ≤ _
        gcongr
      _ ≤ (3*T) * x^2 := by
        have htx := one_le_mul_of_one_le_of_one_le ht1 (one_le_pow₀ hx : 1 ≤ x^2)
        linarith
      _ ≤ (2:ℝ)^Z := by
        apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by norm_num)]
        norm_num
        linarith [Real.log_le_sub_one_of_pos (show 0 < 3*T by positivity)]
  · apply (div_le_iff₀ hl').mpr
    have hf : (n.factorial:ℝ) ≤ T^n := by
      have hnat : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
      exact hnat.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    apply le_trans (Real.log_le_log (pow_pos hp c) (pow_le_pow_left₀ hp.le hf c))
    rw [Real.log_pow, Real.log_pow]
    calc
      _ ≤ T * (T * T) := by
        have hT := Real.log_nonneg ht1
        have htl : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos ht0]
        have hn' : (n:ℝ) ≤ T := by linarith
        gcongr
      _ ≤ Z * Real.log 2 := by linarith

theorem threeShiftFeesN7 {n c m : ℕ} {R C u b H : ℝ}
    (hr : 64 ≤ R) (hc : (c:ℝ) ≤ R) (hm : 1 ≤ m)
    (hC : 0 ≤ C) (hu : C + 193 ≤ u) (hn : n = ⌈R^31⌉₊^2)
    (hH : H ≤ (m:ℝ)*R^C) (hb : b ≤ (m:ℝ)*R^C) :
    let Z := (m:ℝ)*R^u/4
    1 ≤ Z ∧ b + n * H ≤ (Z-1)*Real.log 2 ∧
    1 + c * (((n:ℝ)+1)^c * (((n:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
    Real.log ((n.factorial:ℝ)^c) / Real.log 2 ≤ Z := by
  intro Z
  have hr0 : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have h64 : R ≤ R^64 := by simpa using pow_le_pow_right₀ hr1 (show 1 ≤ 64 by decide)
  refine threeShiftFeeBoundN7 (T := R^64) (by linarith) ?_ (hc.trans h64)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (Real.one_le_rpow hr1 hC)) hH hb ?_
  · rw [hn, Nat.cast_pow]
    have h31 : 1 ≤ R^31 := one_le_pow₀ hr1
    have hceil : (⌈R^31⌉₊:ℝ) ≤ 2*R^31 := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ R^31 by positivity)]
    calc
      _ ≤ (2*R^31)^2 + (R^31)^2 :=
        add_le_add (pow_le_pow_left₀ (by positivity) hceil _) (one_le_pow₀ h31)
      _ = 5 * (R^31)^2 := by ring
      _ ≤ R^2 * (R^31)^2 := by
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = R^64 := by ring
  · dsimp [Z]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    calc
      _ = (m:ℝ)*R^C * (R^64)^3 * 64 := by ring
      _ ≤ (m:ℝ)*R^C * (R^64)^3 * R := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (m:ℝ)*R^(C+193) := by
        rw [Real.rpow_add hr0, show (193:ℝ) = ↑(193:ℕ) by norm_num, Real.rpow_natCast]
        ring
      _ ≤ (m:ℝ)*R^u := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hu)
        (Nat.cast_nonneg _)

#print axioms threeShiftFeesN7
end Q484.MixedSlots
