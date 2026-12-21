import Mathlib

namespace Q484.OneEquation

theorem jLShiftRisk {N δ A tests failure : ℝ} (hN : 1 < N)
    (ht : tests ≤ N ^ A) (hf : 0 ≤ failure) (hb : failure ≤ N ^ (-δ))
    (c : ℕ) (gap : 3 < N ^ (δ * (c : ℝ) - A)) :
    tests * failure ^ c < 1 / 3 := by
  have pos : 0 < N := by linarith
  calc
    tests * failure ^ c ≤ N ^ A * (N ^ (-δ)) ^ c :=
      mul_le_mul ht (pow_le_pow_left₀ hf hb c) (pow_nonneg hf c)
        (Real.rpow_nonneg pos.le _)
    _ = 1 / N ^ (δ * (c : ℝ) - A) := by
      rw [← Real.rpow_mul_natCast pos.le, ← Real.rpow_add pos, one_div,
        ← Real.rpow_neg pos.le]
      congr 1
      ring
    _ < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) gap

theorem jLShiftRiskUniform {N δ A tests failure : ℝ} (hN : 3 ≤ N)
    (ht : tests ≤ N ^ A) (hf : 0 ≤ failure) (hb : failure ≤ N ^ (-δ))
    (c : ℕ) (hc : A + 1 < δ * (c : ℝ)) :
    tests * failure ^ c < 1 / 3 := by
  have hn : 1 < N := by linarith
  apply jLShiftRisk hn ht hf hb c
  refine hN.trans_lt ?_
  simpa only [Real.rpow_one] using
    (Real.rpow_lt_rpow_of_exponent_lt hn
      (show (1 : ℝ) < δ * (c : ℝ) - A by linarith))

theorem jLShiftChoose {N δ A : ℝ} (hN : 1 < N) (hd : 0 < δ) :
    ∃ c : ℕ, A + 1 < δ * (c : ℝ) ∧
      ∀ tests failure : ℝ, tests ≤ N ^ A → 0 ≤ failure → failure ≤ N ^ (-δ) →
        tests * failure ^ c < 1 / 3 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (3 : ℝ) hN
  obtain ⟨c, hc⟩ := exists_nat_gt ((A + (m : ℝ) + 1) / δ)
  have large := (div_lt_iff₀ hd).mp hc
  have nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨c, by nlinarith, ?_⟩
  intro tests failure ht hf hb
  apply jLShiftRisk hN ht hf hb c
  refine hm.trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt hN (by nlinarith)

end Q484.OneEquation
