import Q484.Arch.Taylor

namespace Q484.Arch
set_option maxHeartbeats 1000000

/-- N6Taylor 在 TeX 868 处调用。父卡须将 z,w 换成向量与加性指数参数，
以原截面比值 s 和局部函数 f 实例化，并从 N6MeanActualApproximation
的点态估计给出 hs。两参数的大小限制和 A、‖f‖ 的增长支配仍须父卡证明。 -/
theorem n6JointExponentialTruncation (m R c : ℝ) (z w s f : ℂ) (A : ℝ) (hA : 0 ≤ A) :
    let M := ⌈m * R ^ c⌉₊
    let P := fun u : ℂ => ∑ k ∈ Finset.range M, u ^ k / (k.factorial : ℂ)
    let B := fun u : ℂ => ∑ k ∈ Finset.range M, ‖u ^ k / (k.factorial : ℂ)‖
    let E := Real.exp (‖z‖ + ‖w‖)
    let q := (1 / 2 : ℝ) ^ M
    8 * ‖z‖ ≤ (M : ℝ) → 8 * ‖w‖ ≤ (M : ℝ) → ‖s - f‖ ≤ A * q →
    B z * B w ≤ E ∧
    ‖Complex.exp (z + w) - P z * P w‖ ≤ 4 * E * q ∧
    ‖f * Complex.exp (z + w) - s * (P z * P w)‖ ≤ (A + 4 * ‖f‖) * E * q ∧
    ‖s * Complex.exp (z + w) - f * (P z * P w)‖ ≤ (A + 4 * ‖f‖) * E * q := by
  intro M P B E q hz hw hs
  have hq : 0 ≤ q := by unfold q; positivity
  have hb : B z * B w ≤ E := by
    unfold E
    rw [Real.exp_add]
    exact mul_le_mul (expTaylor_coeff_sum z M) (expTaylor_coeff_sum w M)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
  have hp (u : ℂ) : ‖P u‖ ≤ B u := norm_sum_le _ _
  have hwE : ‖Complex.exp w‖ ≤ E :=
    (Complex.norm_exp_le_exp_norm w).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left (norm_nonneg z)))
  have hzE : ‖P z‖ ≤ E :=
    ((hp z).trans (expTaylor_coeff_sum z M)).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (norm_nonneg w)))
  have he : ‖Complex.exp (z + w) - P z * P w‖ ≤ 4 * E * q := by
    rw [Complex.exp_add, show Complex.exp z * Complex.exp w - P z * P w =
      (Complex.exp z - P z) * Complex.exp w + P z * (Complex.exp w - P w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ q * 2 * E + E * (q * 2) := add_le_add
        (mul_le_mul (expTaylor_error z M hz) hwE (norm_nonneg _) (by positivity))
        (mul_le_mul hzE (expTaylor_error w M hw) (norm_nonneg _) (Real.exp_pos _).le)
      _ = _ := by ring
  have join (a b x : ℂ) (hx : ‖x‖ ≤ E)
      (h : a - b = (s - f) * x + f * (Complex.exp (z + w) - P z * P w)) :
      ‖a - b‖ ≤ (A + 4 * ‖f‖) * E * q := by
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ A * q * E + ‖f‖ * (4 * E * q) := add_le_add
        (mul_le_mul hs hx (norm_nonneg _) (mul_nonneg hA hq))
        (mul_le_mul_of_nonneg_left he (norm_nonneg _))
      _ = _ := by ring
  refine ⟨hb, he, ?_, join _ _ (Complex.exp (z + w))
    ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (norm_add_le z w))) (by ring)⟩
  have hprod : ‖P z * P w‖ ≤ E := by
    rw [norm_mul]
    exact (mul_le_mul (hp z) (hp w) (norm_nonneg _) ((norm_nonneg _).trans (hp z))).trans hb
  exact join _ _ (-(P z * P w)) (by rw [norm_neg]; exact hprod) (by ring)

#print axioms n6JointExponentialTruncation
end Q484.Arch
