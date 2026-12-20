import Q484.Crystal.ExceptionEigenOriginN6

namespace Q484.Crystal
variable {K α D : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem exceptionEigenCommonN6 (A : D →ₐ[ℚ] M₂) (N : α → D → M₂)
    (B : α → M₂) (hd : ∀ i, (B i).det = 1)
    (hB : ∀ i x, B i * N i x = A x * B i)
    (d j : D) (z : K) (hz : z ^ 2 = -3)
    (sq : A d * A d = (-3 : K) • (1 : M₂)) (anti : A j * A d = -(A d * A j))
    (jsq : A j * A j = -1) :
    ∃ (C : M₂) (A' : D →ₐ[ℚ] M₂), C.det = 1 ∧ A' d = !![z,0;0,-z] ∧
      (∀ x, C * A x = A' x * C) ∧ (∀ i, (C * B i).det = 1) ∧
      ∀ i x, C * B i * N i x = A' x * (C * B i) := by
  obtain ⟨C, hC, he⟩ := exceptionEigenOriginN6 (A d) (A j) z hz sq anti jsq
  have hu : IsUnit C.det := hC.symm ▸ isUnit_one
  let A' : D →ₐ[ℚ] M₂ :=
    { toFun := fun x => C * A x * C⁻¹
      map_one' := by rw [map_one, mul_one, Matrix.mul_nonsing_inv C hu]
      map_zero' := by rw [map_zero, mul_zero, zero_mul]
      map_add' := by intros; rw [map_add, mul_add, add_mul]
      map_mul' := by
        intro a b
        rw [map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          mul_assoc (C * A a) C⁻¹ C, Matrix.nonsing_inv_mul C hu, mul_one]
      commutes' := by
        intro q
        rw [A.commutes, ← Algebra.commutes, mul_assoc, Matrix.mul_nonsing_inv C hu, mul_one] }
  have move (x : D) : C * A x = A' x * C := by
    change C * A x = C * A x * C⁻¹ * C
    rw [mul_assoc, Matrix.nonsing_inv_mul C hu, mul_one]
  refine ⟨C, A', hC, ?_, move, fun i => by rw [Matrix.det_mul, hC, hd, one_mul], ?_⟩
  · change C * A d * C⁻¹ = _
    rw [he, mul_assoc, Matrix.mul_nonsing_inv C hu, mul_one]
  · intro i x
    rw [mul_assoc, hB, ← mul_assoc, move, mul_assoc]

#print axioms exceptionEigenCommonN6
end Q484.Crystal

