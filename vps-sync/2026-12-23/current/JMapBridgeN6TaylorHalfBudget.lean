import JMapBridgeN6JointExponentialTruncation

namespace Q484.Arch

private theorem n6HalfAbsorb (L H M : ℕ) (h : 2*(L+H) ≤ M) :
    (2:ℝ)^L * 2^H * (1/2:ℝ)^M ≤ (1/2:ℝ)^(M/2) := by
  have e : L + H + M/2 ≤ M := by omega
  rw [← pow_add, one_div, inv_pow, inv_pow, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) e

/-- 在 N6Taylor 原文第 868 行，先用同一 m,R,c 确定截断阶。
父卡须以向量指数与加性指数的实参代入 z,w，以截面比值及局部函数
代入 s,f，用截面估计消去 A,hA,hs。再由管外增长界选取 H,L 并证明
hzw,hsize,hH,hLH。两种配对使用同一截断多项式，之后再作系数舍入。 -/
theorem n6TaylorHalfBudget (m R c : ℝ) (z w s f : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (H L : ℕ) :
    let M := ⌈m * R ^ c⌉₊
    let P := fun u : ℂ => ∑ k ∈ Finset.range M, u ^ k / (k.factorial : ℂ)
    let B := fun u : ℂ => ∑ k ∈ Finset.range M, ‖u ^ k / (k.factorial : ℂ)‖
    ‖z‖ + ‖w‖ ≤ (H:ℝ) * Real.log 2 →
    A + 4 * ‖f‖ ≤ (2:ℝ)^L →
    8*H ≤ M → 2*(L+H) ≤ M →
    ‖s - f‖ ≤ A * (1/2:ℝ)^M →
    B z * B w ≤ (2:ℝ)^H ∧
    ‖Complex.exp (z+w) - P z * P w‖ ≤ 4 * (2:ℝ)^H * (1/2:ℝ)^M ∧
    ‖f * Complex.exp (z+w) - s * (P z * P w)‖ ≤ (1/2:ℝ)^(M/2) ∧
    ‖s * Complex.exp (z+w) - f * (P z * P w)‖ ≤ (1/2:ℝ)^(M/2) := by
  intro M P B hzw hsize hH hLH hs
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hsum : ‖z‖ + ‖w‖ ≤ (H:ℝ) :=
    hzw.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog)
  have hM : 8*(H:ℝ) ≤ (M:ℝ) := by exact_mod_cast hH
  have hz : 8*‖z‖ ≤ (M:ℝ) := by linarith only [hsum,hM,norm_nonneg w]
  have hw : 8*‖w‖ ≤ (M:ℝ) := by linarith only [hsum,hM,norm_nonneg z]
  have he : Real.exp (‖z‖ + ‖w‖) ≤ (2:ℝ)^H := by
    refine (Real.exp_le_exp.mpr hzw).trans_eq ?_
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  obtain ⟨mass,tail,left,right⟩ := n6JointExponentialTruncation m R c z w s f A hA hz hw hs
  have budget : (A + 4*‖f‖) * Real.exp (‖z‖ + ‖w‖) * (1/2:ℝ)^M ≤
      (1/2:ℝ)^(M/2) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hsize he (Real.exp_pos _).le (by positivity)) (show 0 ≤ (1/2:ℝ)^M by positivity)).trans
        (n6HalfAbsorb L H M hLH)
  exact ⟨mass.trans he,tail.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)),
    left.trans budget,right.trans budget⟩

#print axioms n6TaylorHalfBudget
end Q484.Arch
