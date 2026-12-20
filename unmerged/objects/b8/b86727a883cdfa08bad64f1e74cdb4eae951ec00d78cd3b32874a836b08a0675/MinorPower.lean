import Mathlib

namespace Q484.Tensor
open Filter Real

theorem sepMinorPower {α : Type*} {l : Filter α} {m : α → ℝ}
    (hm : Tendsto m l atTop) :
    ∀ᶠ t in l, (∀ n B : ℕ, n ≤ 7 → (B : ℝ)^(n+1) ≤ m t →
      (((n+1)*n.factorial*B^n : ℕ) : ℤ) ≤ (⌊m t ^ (9/10 : ℝ)⌋₊ : ℤ)) ∧
      (⌊m t ^ (9/10 : ℝ)⌋₊ : ℤ) <
        |(2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1| := by
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/40 by norm_num)).comp hm).eventually
      (eventually_ge_atTop 40320)] with t ht hlarge
  change 40320 ≤ m t ^ (1/40 : ℝ) at hlarge
  have hpos := zero_lt_one.trans_le ht
  constructor
  · intro n B hn hB
    have hc : (((n+1)*n.factorial : ℕ) : ℝ) ≤ 40320 := by
      exact_mod_cast (show (n+1)*n.factorial ≤ 40320 by
        rw [← Nat.factorial_succ]
        exact (Nat.factorial_le (Nat.succ_le_succ hn)).trans (by decide))
    have hpow : (B:ℝ)^n ≤ m t ^ (7/8 : ℝ) := by
      by_cases hz : B = 0
      · subst B
        exact (pow_le_one₀ (by positivity : (0:ℝ) ≤ (↑(0:ℕ) : ℝ)) (by norm_num) (n := n)).trans
          (Real.one_le_rpow ht (by norm_num))
      have hb : (1:ℝ) ≤ B := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      apply le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (Real.rpow_pos_of_pos hpos (7/8:ℝ)).le
      rw [← Real.rpow_mul_natCast hpos.le, show (7/8:ℝ) * (↑(8:ℕ):ℝ) = (↑(7:ℕ):ℝ) by norm_num,
        Real.rpow_natCast, ← pow_mul]
      exact (pow_le_pow_right₀ hb (show n*8 ≤ (n+1)*7 by omega)).trans
        (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hB 7)
    suffices (n+1)*n.factorial*B^n ≤ ⌊m t ^ (9/10 : ℝ)⌋₊ by exact_mod_cast this
    apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (mul_le_mul (hc.trans hlarge) hpow (by positivity) (by positivity)).trans
      (by rw [← Real.rpow_add hpos]; norm_num)
  · let k := ⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊
    have hlog : 0 < log 2 := Real.log_pos (by norm_num)
    have hu : m t ^ (19/20 : ℝ) < (2:ℝ)^k * 2 := by
      rw [← pow_succ, Real.rpow_def_of_pos hpos, ← Real.exp_log (show 0 < (2:ℝ)^(k+1) by positivity),
        Real.log_pow, Real.exp_lt_exp, Nat.cast_add, Nat.cast_one]
      have hk : (19/20 : ℝ) * (log (m t) / log 2) < (k:ℝ)+1 := Nat.lt_floor_add_one _
      rw [← mul_div_assoc, div_lt_iff₀ hlog] at hk
      linarith only [hk]
    have hbig : (4:ℝ) ≤ m t ^ (1/20 : ℝ) :=
      (show (4:ℝ) ≤ 40320 by norm_num).trans (hlarge.trans
        (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)))
    have hmul := mul_le_mul_of_nonneg_left hbig (Real.rpow_pos_of_pos hpos (9/10:ℝ)).le
    rw [← Real.rpow_add hpos, show (9/10:ℝ)+1/20 = 19/20 by norm_num] at hmul
    apply lt_of_lt_of_le _ (le_abs_self _)
    have hr : (⌊m t ^ (9/10 : ℝ)⌋₊ : ℝ) < (2:ℝ)^k - 1 := by
      linarith only [hu, hmul, Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 9/10),
        Nat.floor_le (Real.rpow_pos_of_pos hpos (9/10:ℝ)).le]
    exact_mod_cast hr

#print axioms sepMinorPower
end Q484.Tensor


