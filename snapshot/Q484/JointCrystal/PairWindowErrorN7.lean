import Mathlib

namespace Q484.MovingCompare

theorem pairWindowErrorN7 {d m₀ n : ℕ} {C ε P T : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hsmall : ε ≤ (2:ℝ)^(-T))
    (budget : (n:ℝ) * ((d:ℝ)*(C*m₀) + 2) ≤ (T - 3*P) * Real.log 2) :
    (n:ℝ) * ε * (Real.exp ((d:ℝ)*(C*m₀)) + ε)^(n - 1) ≤ (2:ℝ)^(-3*P) := by
  let a := (d:ℝ)*(C*m₀)
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : ε ≤ 1 := hsmall.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hT))
  have hbase : Real.exp a + ε ≤ Real.exp (a+1) := by
    rw [Real.exp_add]
    have e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    nlinarith [Real.add_one_le_exp a, mul_le_mul_of_nonneg_left e (Real.exp_pos a).le]
  have hn : (n:ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
  have hp : (Real.exp a + ε)^(n-1) ≤ Real.exp (a+1)^n := by
    exact (pow_le_pow_left₀ (by positivity) hbase (n-1)).trans
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by linarith)) (Nat.sub_le n 1))
  change (n:ℝ) * ε * (Real.exp a + ε)^(n-1) ≤ _
  calc
    _ ≤ Real.exp n * (2:ℝ)^(-T) * Real.exp (a+1)^n :=
      mul_le_mul (mul_le_mul hn hsmall hε (Real.exp_pos _).le) hp
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      change (n:ℝ) * (a + 2) ≤ _ at budget
      linarith only [budget]

theorem pairWindowErrorScaleN7 {d m₀ n R : ℕ} {C ε P T : ℝ}
    (hR : 0 < R) (hr : 4 * R^3 * n ≤ R^8)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hsmall : ε ≤ (2:ℝ)^(-T))
    (budget : (R:ℝ)^5 * ((d:ℝ)*(C*m₀) + 2) ≤ 4 * ((T - 3*P) * Real.log 2)) :
    (n:ℝ) * ε * (Real.exp ((d:ℝ)*(C*m₀)) + ε)^(n - 1) ≤ (2:ℝ)^(-3*P) := by
  have hn : 4 * (n:ℝ) ≤ (R:ℝ)^5 := by
    apply le_of_mul_le_mul_left _ (show 0 < (R:ℝ)^3 by positivity)
    have h : 4 * (R:ℝ)^3 * n ≤ (R:ℝ)^8 := by exact_mod_cast hr
    linarith only [h]
  apply pairWindowErrorN7 hC hε hT hsmall
  have h := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ (d:ℝ)*(C*m₀) + 2 by positivity)
  linarith only [h, budget]

#print axioms pairWindowErrorN7
#print axioms pairWindowErrorScaleN7
end Q484.MovingCompare
