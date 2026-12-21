import Q484.Crystal.ExceptionNeroConicWeights

namespace Q484.Crystal

def neroSquareTrueMatrices {E : Type} [Field E] (w : E) :
    Fin 3 → Matrix (Fin 2) (Fin 2) E :=
  ![1, (5 : E)⁻¹ • !![-4,3;-3,-4], (14 : E)⁻¹ • !![-13,3*w;3*w,-13]]

theorem exceptionNeroSquareTrue {E : Type} [Field E] [NumberField E] [Algebra E ℂ]
    (x y w : E) (hw : w^2 = -3) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ α : Fin 3 → ℂ, (∀ i, IsAlgebraic ℚ (α i)) ∧ LinearIndependent ℚ α ∧
      ∀ δ : ℂ, ∑ i, α i *
        (δ * algebraMap E ℂ ((neroSquareTrueMatrices w i).mulVec ![x,y] 0)) *
        (δ * algebraMap E ℂ ((neroSquareTrueMatrices w i).mulVec ![x,y] 1)) = 0 := by
  obtain ⟨a,ha,hi,hz⟩ := exceptionNeroConicWeights x y w hw hxy
  let m : Fin 3 → ℚ := ![1,25,196]
  refine ⟨fun i => m i • a i, ?_, ?_, ?_⟩
  · intro i
    change IsAlgebraic ℚ (m i • a i)
    rw [Algebra.smul_def]
    exact (isAlgebraic_algebraMap (m i)).mul (ha i)
  · apply Fintype.linearIndependent_iff.mpr
    intro r h i
    have e : ∑ j, (r j * m j) • a j = 0 := by
      simpa only [mul_smul] using h
    have hm : m i ≠ 0 := by fin_cases i <;> norm_num [m]
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hi
      (fun j => r j * m j) e i)).resolve_right hm
  · intro δ
    have scale (i : Fin 3) : m i • a i = algebraMap ℚ ℂ (m i) * a i :=
      Algebra.smul_def _ _
    norm_num [Fin.sum_univ_succ] at hz
    simp only [scale]
    norm_num [neroSquareTrueMatrices, m, Fin.sum_univ_succ, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    have h5 : algebraMap E ℂ 5 = 5 := by
      simpa using (map_natCast (algebraMap E ℂ) 5)
    have h14 : algebraMap E ℂ 14 = 14 := by
      simpa using (map_natCast (algebraMap E ℂ) 14)
    rw [h5, h14]
    linear_combination δ^2 * hz

#print axioms exceptionNeroSquareTrue
end Q484.Crystal
