import Q484.Crystal.Unipotent

namespace Q484.Crystal

theorem exceptionNeroSquareFrame (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 ∧ A.mulVec ![1,0] = u := by
  obtain ⟨a,b,h⟩ : ∃ a b : ℂ, u 0 * b - a * u 1 = 1 := by
    by_cases h : u 0 = 0
    · have h₁ : u 1 ≠ 0 := by
        intro hz
        apply hu
        funext i
        fin_cases i <;> simp [h,hz]
      exact ⟨-(u 1)⁻¹, 0, by simp [h₁]⟩
    · exact ⟨0, (u 0)⁻¹, by simp [h]⟩
  refine ⟨!![u 0,a;u 1,b], ?_, ?_⟩
  · simpa [Matrix.det_fin_two] using h
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem exceptionNeroSquareMoveMatrix (u v : Fin 2 → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 ∧ M.mulVec u = v := by
  obtain ⟨A, hA, ha⟩ := exceptionNeroSquareFrame u hu
  obtain ⟨B, hB, hb⟩ := exceptionNeroSquareFrame v hv
  refine ⟨B * A⁻¹, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hA, hB, inv_one, one_mul]
  · have unit : IsUnit A.det := hA.symm ▸ isUnit_one
    rw [← ha, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul A unit,
      Matrix.mul_one, hb]

theorem exceptionNeroSquareMove (u v : Fin 2 → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ z : Fin 5 → ℂ, (fiveShears z).mulVec u = v := by
  obtain ⟨M,hd,hm⟩ := exceptionNeroSquareMoveMatrix u v hu hv
  obtain ⟨z,hz⟩ := fiveShears_surj M hd
  exact ⟨z, by rw [hz, hm]⟩

#print axioms exceptionNeroSquareMove
end Q484.Crystal
