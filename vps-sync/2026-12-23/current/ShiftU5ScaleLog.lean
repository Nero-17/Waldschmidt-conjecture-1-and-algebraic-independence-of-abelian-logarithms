import Mathlib
open Filter Real Asymptotics
namespace Q484.Sampling
noncomputable section

def shiftU5Envelope (d k m : ℕ) : ℕ :=
  let X := Real.logb 2 m
  let R := (2 : ℝ) ^ (Real.logb 2 X ^ 2)
  let L := ⌈X ^ 3⌉₊
  max (m ^ k) (max (⌈(m : ℝ) * R ^ 40⌉₊ - 1 + d)
    (⌈(m : ℝ) * R ^ 20⌉₊ - 1 + ((1 + d * L) ^ k - (d * L) ^ k)))

private theorem shiftU5Square : ∀ᶠ x : ℝ in atTop, Real.logb 2 x ^ 2 ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < Real.log 2 ^ 2 from pow_pos (Real.log_pos (by norm_num)) _)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  simp only [Real.rpow_one, Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log x)), abs_of_nonneg hx0] at hx
  rw [Real.logb, div_pow, div_le_iff₀ (pow_pos (Real.log_pos (by norm_num)) _), mul_comm x]
  exact hx

private theorem shiftU5Plus {m a b t : ℕ} (hm : 2 ≤ m)
    (ha : a ≤ m ^ t) (hb : b ≤ m ^ t) : a + b ≤ m ^ (t+1) := by
  rw [pow_succ]
  exact (Nat.add_le_add ha hb).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hm)

theorem shiftU5ScaleLog (d k : ℕ) :
    (fun m : ℕ => Real.logb 2 (shiftU5Envelope d k m)) =O[atTop]
      (fun m : ℕ => Real.logb 2 m) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have ht : Tendsto (fun m : ℕ => Real.logb 2 m) atTop atTop :=
    (Real.tendsto_logb_atTop h2).comp tendsto_natCast_atTop_atTop
  refine Asymptotics.IsBigO.of_bound ((41 + 5*k + 1 : ℕ) : ℝ) ?_
  filter_upwards [ht.eventually shiftU5Square, eventually_ge_atTop 2,
    eventually_ge_atTop d] with m hs hm hd
  have hm1 : 1 ≤ m := by omega
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have mp : (0 : ℝ) < m := by linarith
  let X := Real.logb 2 m
  let R := (2 : ℝ) ^ (Real.logb 2 X ^ 2)
  have hR : R ≤ m := (Real.rpow_le_rpow_of_exponent_le h2.le hs).trans_eq
    (Real.rpow_logb (by norm_num) (by norm_num) mp)
  have hX : X ≤ m := by
    have h : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    simpa [X, Real.logb, Real.log_pow, mul_div_assoc, (Real.log_pos h2).ne'] using
      Real.logb_le_logb_of_le h2 mp h
  have hL : ⌈X ^ 3⌉₊ ≤ m ^ 3 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact pow_le_pow_left₀ (Real.logb_nonneg h2 mr) hX _
  have hJ (n : ℕ) : ⌈(m : ℝ) * R ^ n⌉₊ - 1 ≤ m ^ (n+1) := by
    refine (Nat.sub_le _ _).trans (Nat.ceil_le.mpr ?_)
    push_cast
    rw [pow_succ, mul_comm ((m : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold R; positivity) hR _) mp.le
  have hP : 1 + d * ⌈X ^ 3⌉₊ ≤ m ^ 5 := by
    apply shiftU5Plus (t := 4) hm (one_le_pow₀ hm1)
    simpa [pow_succ, mul_comm] using Nat.mul_le_mul hd hL
  have hB : shiftU5Envelope d k m ≤ m ^ (41 + 5*k + 1) := by
    unfold shiftU5Envelope
    dsimp only
    refine max_le (pow_le_pow_right₀ hm1 (by omega)) (max_le ?_ ?_)
    · apply shiftU5Plus hm
      · exact (hJ 40).trans (pow_le_pow_right₀ hm1 (by omega))
      · exact hd.trans (by simpa using (pow_le_pow_right₀ hm1 (show 1 ≤ 41 + 5*k by omega)))
    · apply shiftU5Plus hm
      · exact (hJ 20).trans (pow_le_pow_right₀ hm1 (by omega))
      · refine (Nat.sub_le _ _).trans ((Nat.pow_le_pow_left hP k).trans ?_)
        rw [← pow_mul]
        exact pow_le_pow_right₀ hm1 (by omega)
  have hE : 1 ≤ shiftU5Envelope d k m := (one_le_pow₀ hm1).trans
    (show m ^ k ≤ shiftU5Envelope d k m from le_max_left _ _)
  have he : (1 : ℝ) ≤ shiftU5Envelope d k m := by exact_mod_cast hE
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.logb_nonneg h2 he),
    abs_of_nonneg (Real.logb_nonneg h2 mr)]
  rw [← Real.logb_pow]
  exact Real.logb_le_logb_of_le h2 (by linarith) (by exact_mod_cast hB)
end
end Q484.Sampling
