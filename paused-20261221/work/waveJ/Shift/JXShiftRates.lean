import Mathlib

namespace Q484.JXShiftRates

-- Q484, line 920. The powers a and b bound the two numbers of tests.
theorem shiftRatioBound (M N H G L : ℝ)
    (hn : 0 < N) (hg : 0 < G) (hl : 0 ≤ L)
    (hm : M * N ^ 2 ≤ H * G) (hh : L * H ≤ N) :
    L * M / G ≤ 1 / N := by
  rw [div_le_div_iff₀ hg hn, one_mul]
  apply le_of_mul_le_mul_right _ hn
  calc
    L * M * N * N = L * (M * N ^ 2) := by ring
    _ ≤ L * (H * G) := mul_le_mul_of_nonneg_left hm hl
    _ = L * H * G := by ring
    _ ≤ N * G := mul_le_mul_of_nonneg_right hh hg.le
    _ = G * N := mul_comm _ _

theorem shiftTestBudget (M N H G L a : ℝ) (c : ℕ)
    (hn : 1 < N) (hg : 0 < G) (hl : 0 ≤ L) (hm0 : 0 ≤ M)
    (hm : M * N ^ 2 ≤ H * G) (hh : L * H ≤ N)
    (hc : a + 1 < (c : ℝ)) :
    N ^ a * (L * M / G) ^ c < 1 / N := by
  have hn0 : 0 < N := by linarith
  have hb := shiftRatioBound M N H G L hn0 hg hl hm hh
  calc
    N ^ a * (L * M / G) ^ c ≤ N ^ a * (1 / N) ^ c :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hb c) (Real.rpow_nonneg hn0.le _)
    _ = N ^ a / N ^ c := by rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    _ < 1 / N := by
      rw [div_lt_div_iff₀ (by positivity : 0 < N ^ c) hn0, one_mul]
      simpa only [Real.rpow_add hn0, Real.rpow_one, Real.rpow_natCast] using
        (Real.rpow_lt_rpow_of_exponent_lt hn hc)

theorem archRateHalf (P G L J N ε : ℝ)
    (hN : 1 < N) (hL : 0 ≤ L)
    (h : P / G ≤ J * N ^ (-ε))
    (hJ : L * J ≤ N ^ (ε / 2)) :
    L * P / G ≤ N ^ (-ε / 2) := by
  have hn : 0 < N := by linarith
  rw [mul_div_assoc]
  calc
    _ ≤ L * (J * N ^ (-ε)) := mul_le_mul_of_nonneg_left h hL
    _ = L * J * N ^ (-ε) := (mul_assoc _ _ _).symm
    _ ≤ N ^ (ε / 2) * N ^ (-ε) :=
      mul_le_mul_of_nonneg_right hJ (Real.rpow_nonneg hn.le _)
    _ = N ^ (-ε / 2) := by
      rw [← Real.rpow_add hn]
      congr 1
      ring

theorem archTotalCost (P G L J N ε b : ℝ) (c : ℕ)
    (hN : 1 < N) (hP : 0 ≤ P) (hG : 0 < G) (hL : 0 ≤ L)
    (h : P / G ≤ J * N ^ (-ε))
    (hJ : L * J ≤ N ^ (ε / 2))
    (hc : b + 1 < (c : ℝ) * ε / 2) :
    N ^ b * (L * P / G) ^ c < 1 / N := by
  have hn : 0 < N := by linarith
  have hr := archRateHalf P G L J N ε hN hL h hJ
  have hp : ∀ n : ℕ, (N ^ (-ε / 2)) ^ n = N ^ ((-ε / 2) * (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← Real.rpow_add hn, Nat.cast_succ, mul_add, mul_one]
  calc
    _ ≤ N ^ b * (N ^ (-ε / 2)) ^ c :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr c)
        (Real.rpow_nonneg hn.le _)
    _ = N ^ (b + (-ε / 2) * (c : ℝ)) := by
      rw [hp c, ← Real.rpow_add hn]
    _ < N ^ (-1 : ℝ) := by
      apply Real.rpow_lt_rpow_of_exponent_lt hN
      linarith
    _ = 1 / N := by rw [Real.rpow_neg_one, one_div]

theorem threeCosts {N x y z : ℝ} (hn : 3 ≤ N)
    (hx : x < 1 / N) (hy : y < 1 / N) (hz : z < 1 / 3) :
    x + y + z < 1 := by
  have h : 1 / N ≤ (1 : ℝ) / 3 := one_div_le_one_div_of_le (by norm_num) hn
  linarith

theorem simultaneousBudget (M P N H G L J ε a b z : ℝ) (c : ℕ)
    (hn : 3 ≤ N) (hg : 0 < G) (hl : 0 ≤ L) (hm0 : 0 ≤ M) (hp : 0 ≤ P)
    (hm : M * N ^ 2 ≤ H * G) (hh : L * H ≤ N)
    (h : P / G ≤ J * N ^ (-ε)) (hJ : L * J ≤ N ^ (ε / 2))
    (ha : a + 1 < (c : ℝ)) (hb : b + 1 < (c : ℝ) * ε / 2)
    (hz : z < 1 / 3) :
    N ^ a * (L * M / G) ^ c + N ^ b * (L * P / G) ^ c + z < 1 := by
  have hn1 : 1 < N := by linarith
  exact threeCosts hn (shiftTestBudget M N H G L a c hn1 hg hl hm0 hm hh ha)
    (archTotalCost P G L J N ε b c hn1 hp hg hl h hJ hb) hz

end Q484.JXShiftRates
