import Q484.JointCrystal.PairRealSingleCompleteN7
namespace Q484.JointCrystal
set_option maxRecDepth 8192

theorem pairRealShiftHeight23 {T R : ℝ} (hr : 50 ≤ R) (ht : 1 ≤ T) :
    T * R^2 * (1 + (⌈R^2⌉₊ : ℝ) * Real.log 2) ≤
      (⌈T * R^5⌉₊ : ℝ) * Real.log 2 := by
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1 <;> norm_num
  have h2 : 1 ≤ R^2 := by nlinarith
  have hc : (⌈R^2⌉₊ : ℝ) ≤ 2 * R^2 := by linarith [Nat.ceil_lt_add_one (sq_nonneg R)]
  have hh : 1 + (⌈R^2⌉₊ : ℝ) * Real.log 2 ≤ R^3 * Real.log 2 := by
    have hg : (⌈R^2⌉₊ : ℝ) + 2 ≤ R^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg R)]
    linarith only [hl, mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ Real.log 2)]
  calc
    _ ≤ T * R^2 * (R^3 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg (by linarith) (sq_nonneg R))
    _ = T * R^5 * Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by linarith)

theorem pairRealShiftBudget23 {m exponent : ℕ} {R row base cap budget : ℝ}
    (hr : 50 ≤ R) (hm : 1 ≤ m) (hrow : 0 ≤ row)
    (hu : row ≤ (m:ℝ)*R^exponent) (hb : base ≤ (m:ℝ)*R^exponent)
    (hc : cap ≤ (m:ℝ)*R^exponent) (hg : budget ≤ (m:ℝ)*R^exponent) :
    ∃ bits : ℕ, base + ((⌈R^31⌉₊^2:ℕ):ℝ)*row ≤ bits * Real.log 2 ∧
      cap ≤ (m:ℝ)*R^(exponent+72) ∧ (bits:ℝ) ≤ (m:ℝ)*R^(exponent+72) ∧
      budget ≤ (m:ℝ)*R^(exponent+72) := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  let X := (m:ℝ)*R^exponent
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (one_le_pow₀ hr1)
  have hx0 : 0 ≤ X := by linarith
  have h62 : 1 ≤ R^62 := one_le_pow₀ hr1
  have h31 : 1 ≤ R^31 := one_le_pow₀ hr1
  have hceil : (⌈R^31⌉₊ : ℝ) ≤ 2*R^31 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ R^31 by positivity)]
  have hs : ((⌈R^31⌉₊^2:ℕ):ℝ) ≤ 4*R^62 := by
    rw [Nat.cast_pow]
    convert pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hceil 2 using 1 <;> ring
  have hlarge : 11 * (X*R^62) ≤ (m:ℝ)*R^(exponent+72) := by
    have ht : 11 ≤ R^10 := le_trans (by linarith : 11 ≤ R) (le_self_pow₀ hr1 (by decide))
    rw [pow_add, show (72:ℕ) = 62 + 10 by decide, pow_add R 62 10]
    unfold X
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (m:ℝ)*R^exponent*R^62 by positivity)]
  have hxx : X ≤ X*R^62 := by simpa using mul_le_mul_of_nonneg_left h62 hx0
  have hlim : X ≤ (m:ℝ)*R^(exponent+72) := by linarith
  refine ⟨⌈10*(X*R^62)⌉₊, ?_, hc.trans hlim, ?_, hg.trans hlim⟩
  · have hl : (1:ℝ)/2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1 <;> norm_num
    change base ≤ X at hb
    change row ≤ X at hu
    have hmul := mul_le_mul hs hu hrow (by positivity)
    have hlog := mul_le_mul (Nat.le_ceil (10*(X*R^62))) hl (by norm_num) (by positivity)
    linarith only [hmul, hb, hxx, hlog]
  · have hpos : 0 ≤ 10*(X*R^62) :=
      mul_nonneg (by norm_num) (hx0.trans hxx)
    have hround : (⌈10*(X*R^62)⌉₊ : ℝ) < 10*(X*R^62) + 1 :=
      (show ∀ y : ℝ, 0 ≤ y → (⌈y⌉₊ : ℝ) < y + 1 from fun _ hy => Nat.ceil_lt_add_one hy) _ hpos
    exact hround.le.trans ((show 10*(X*R^62) + 1 ≤ 11*(X*R^62) by
      linarith only [hx.trans hxx]).trans hlarge)

#print axioms pairRealShiftHeight23
#print axioms pairRealShiftBudget23
end Q484.JointCrystal
