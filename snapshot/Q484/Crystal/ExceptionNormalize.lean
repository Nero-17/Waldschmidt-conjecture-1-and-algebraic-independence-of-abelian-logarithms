import Mathlib

namespace Q484.Crystal

variable {K : Type} [Field K] [DecidableEq K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- Recover the normalized comparison and the normalized swap coefficient.
The second branch also covers a vanishing lower-right entry of the frame. -/
theorem exceptionNormalize (N D J : M₂) (u v y z : K) (hu : u ≠ v)
    (h₀ : N 0 0 = 1) (h₁ : N.det = 1)
    (hd : N * D = !![u, 0; 0, v] * N)
    (hj : N * J = !![0, y; z, 0] * N) :
    N 1 0 = D 1 0 / (v - u) ∧
    N 0 1 = (if D 1 0 = 0 then D 0 1 / (u - v) else (u - D 0 0) / D 1 0) ∧
    N 1 1 = 1 + N 0 1 * N 1 0 ∧
    y = J 0 1 + N 0 1 * J 1 1 - N 0 1 * (J 0 0 + N 0 1 * J 1 0) := by
  have eqD (i j : Fin 2) := congrArg (fun A : M₂ => A i j) hd
  have eqJ (j : Fin 2) := congrArg (fun A : M₂ => A 0 j) hj
  have d₀ := eqD 0 0
  have d₁ := eqD 0 1
  have d₂ := eqD 1 0
  have d₃ := eqD 1 1
  have j₀ := eqJ 0
  have j₁ := eqJ 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h₀] at d₀ d₁ d₂ d₃ j₀ j₁
  rw [Matrix.det_fin_two, h₀, one_mul] at h₁
  have hc : N 1 0 = D 1 0 / (v - u) := by
    apply (eq_div_iff (sub_ne_zero.mpr hu.symm)).2
    linear_combination N 1 0 * d₀ - d₂ + D 1 0 * h₁
  refine ⟨hc, ?_, by linear_combination h₁, ?_⟩
  · split
    next hz =>
        rw [hz, zero_div] at hc
        simp [hc] at h₁
        simp [hc, h₁] at d₃
        apply (eq_div_iff (sub_ne_zero.mpr hu)).2
        rw [d₃] at d₁
        linear_combination -d₁
    next hn =>
        apply (eq_div_iff hn).2
        linear_combination d₀
  · linear_combination N 0 1 * j₀ - j₁ - y * h₁

#print axioms exceptionNormalize

theorem exceptionNormalizeMem (F : Subfield K) (N D J : M₂) (u v y z : K)
    (hu : u ≠ v) (h₀ : N 0 0 = 1) (h₁ : N.det = 1)
    (hd : N * D = !![u, 0; 0, v] * N)
    (hj : N * J = !![0, y; z, 0] * N)
    (mu : u ∈ F) (mv : v ∈ F)
    (md : ∀ i j, D i j ∈ F) (mj : ∀ i j, J i j ∈ F) :
    (∀ i j, N i j ∈ F) ∧ y ∈ F := by
  classical
  obtain ⟨hc,hb,hd',hy⟩ := exceptionNormalize N D J u v y z hu h₀ h₁ hd hj
  have mc : N 1 0 ∈ F := by
    rw [hc]
    exact F.div_mem (md _ _) (F.sub_mem mv mu)
  have mb : N 0 1 ∈ F := by
    rw [hb]
    split
    · exact F.div_mem (md _ _) (F.sub_mem mu mv)
    · exact F.div_mem (F.sub_mem mu (md _ _)) (md _ _)
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · exact h₀.symm ▸ F.one_mem
    · exact mb
    · exact mc
    · change N 1 1 ∈ F
      rw [hd']
      exact F.add_mem F.one_mem (F.mul_mem mb mc)
  · rw [hy]
    exact F.sub_mem (F.add_mem (mj _ _) (F.mul_mem mb (mj _ _)))
      (F.mul_mem mb (F.add_mem (mj _ _) (F.mul_mem mb (mj _ _))))

#print axioms exceptionNormalizeMem

/-- Rescaling the two CM eigenlines preserves determinant one and changes
the upper swap coefficient by the inverse square of the leading entry. -/
theorem exceptionNormalizeScale (M D J : M₂) (u v x w a : K)
    (ha : a ≠ 0) (h₀ : M 0 0 = a) (h₁ : M.det = 1)
    (hd : M * D = !![u, 0; 0, v] * M)
    (hj : M * J = !![0, x; w, 0] * M) :
    let N := !![a⁻¹, 0; 0, a] * M
    N 0 0 = 1 ∧ N.det = 1 ∧ N * D = !![u, 0; 0, v] * N ∧
      N * J = !![0, x / a ^ 2; w * a ^ 2, 0] * N := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h₀, ha]
  · rw [Matrix.det_mul, h₁, mul_one, Matrix.det_fin_two]
    simp [ha]
  · rw [Matrix.mul_assoc, hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · rw [Matrix.mul_assoc, hj, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring

#print axioms exceptionNormalizeScale
end Q484.Crystal
