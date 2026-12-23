import Mathlib

namespace Q484.PackSeven

/- N6Kodaira 在 n6CreationJet 的 dom 位调用 n6FrameCurvatureScale G K₀ columns M。
原链须选择实际标架，识别单位势 Hessian G 及其 M 次幂的交换子系数 M • G，
并逐列证明 columns。二次型下界在单基向量上只给对角下界，不能替代列界。 -/
theorem n6FrameCurvatureScale {I : Type*} [Fintype I] [DecidableEq I]
    (G : I → I → ℝ) (c : ℝ)
    (columns : ∀ i, c + ∑ j ∈ Finset.univ.erase i, |G j i| ≤ G i i) :
    ∀ M : ℕ,
      let H := fun j i => (M : ℝ) * G j i
      ∀ i, c * (M : ℝ) + ∑ j ∈ Finset.univ.erase i, |H j i| ≤ H i i := by
  intro M H i
  have hm : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have scaled := mul_le_mul_of_nonneg_left (columns i) hm
  rw [mul_add, Finset.mul_sum, mul_comm (M : ℝ) c] at scaled
  simpa only [H, abs_mul, abs_of_nonneg hm] using scaled

theorem n6FrameCurvatureDiagonal {I : Type*} [Fintype I]
    (G : I → I → ℝ) (c : ℝ) (_symm : ∀ i j, G i j = G j i)
    (lower : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, G j i * x i * x j) :
    ∀ i, c ≤ G i i := by
  classical
  intro i
  let x : I → ℝ := fun j => if j = i then 1 else 0
  have norm : (∑ j, x j ^ 2) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [x]
    · intro k _ hk
      simp [x, hk]
    · simp
  have quad : (∑ k, ∑ j, G j k * x k * x j) = G i i := by
    rw [Finset.sum_eq_single i]
    · simp [x, mul_ite]
    · intro k _ hk
      simp [x, hk]
    · simp
  simpa only [norm, quad, mul_one] using lower x

#print axioms n6FrameCurvatureScale
#print axioms n6FrameCurvatureDiagonal
end Q484.PackSeven
