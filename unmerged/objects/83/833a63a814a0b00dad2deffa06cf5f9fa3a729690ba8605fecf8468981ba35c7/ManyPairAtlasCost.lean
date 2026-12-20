import Q484.JointCrystal.ManyPairAtlasDen
namespace Q484.JointCrystal
set_option maxHeartbeats 800000

private theorem atlasTwoFact (n : ℕ) : 2^n ≤ 2*n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; decide
    rw [pow_succ,Nat.factorial_succ,← mul_assoc, mul_right_comm 2 (n+1)]
    exact (Nat.mul_le_mul_right 2 ih).trans (Nat.mul_le_mul_left _ (by omega))

theorem manyPairAtlasRightCost {T card b : ℕ} {P R : ℝ}
    (hcard : 0 < card) (hb : 0 < b) (hp : 1 ≤ P) (hr : 1 ≤ R)
    (hc : Real.log b ≤ R) (h : ((card * T.factorial : ℕ) : ℝ) ≤ (2:ℝ)^P) :
    Real.log ((card * b^T * T.factorial : ℕ) : ℝ) ≤ 3*P*R := by
  have hv : (2:ℝ)^T ≤ 2*(card * T.factorial : ℕ) := by
    exact_mod_cast (atlasTwoFact T).trans
      (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hcard))
  have hT : (T:ℝ) ≤ 1 + P := by
    apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ) < 2)).le_iff_le.mp
    rw [Real.rpow_natCast,Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    exact hv.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at hlog
  rw [mul_right_comm card, Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Nat.cast_pow,Real.log_pow]
  have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) T)
  have hu := mul_le_mul_of_nonneg_right hT (show 0 ≤ R by linarith)
  have h1 : P * Real.log 2 ≤ P := mul_le_of_le_one_right (by linarith) (by linarith [Real.log_two_lt_d9])
  linarith only [hlog,hm,hu,h1,le_mul_of_one_le_right (show 0 ≤ P by linarith) hr,
    le_mul_of_one_le_left (show 0 ≤ R by linarith) hp]

theorem manyPairAtlasLiftCost {p : ℕ} (hp : 1 < p) {M : ℝ} (hm : 0 ≤ M) :
    2 * (⌈M / (Real.log p / Real.log 2)⌉₊:ℝ) * Real.log p ≤ 2*M + 2*Real.log p := by
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Nat.ceil_lt_add_one (show 0 ≤ M / (Real.log p / Real.log 2) by positivity)
  rw [div_div_eq_mul_div] at h
  have hx := mul_lt_mul_of_pos_right h hlog
  rw [add_mul,div_mul_cancel₀ _ hlog.ne',one_mul] at hx
  linarith only [hx,mul_le_of_le_one_right hm (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])]

#print axioms manyPairAtlasRightCost
#print axioms manyPairAtlasLiftCost
end Q484.JointCrystal

