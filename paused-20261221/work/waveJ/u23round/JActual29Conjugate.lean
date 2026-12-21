import JActual29Comparison
namespace Q484.Crystal
theorem actual29_conjugate
    {K R C Y : Type*} [Field K] [AddCommGroup R] [Module K R]
    [AddCommGroup C] [Module K C] [AddCommGroup Y] [Module K Y]
    (rB : Module.Basis (Fin 2) K R) (dB : Module.Basis (Fin 2) K Y)
    (ref : C ≃ₗ[K] R) (moving : C ≃ₗ[K] Y) (u : Module.End K C)
    (X : Matrix (Fin 2) (Fin 2) K)
    (hX : X.det = 1) (rX : X.transpose = LinearMap.toMatrix rB dB (ref.symm.trans moving).toLinearMap) :
    let A := LinearMap.toMatrix rB rB
      (ref.toLinearMap.comp (u.comp ref.symm.toLinearMap))
    let M := LinearMap.toMatrix dB dB
      (moving.toLinearMap.comp (u.comp moving.symm.toLinearMap))
    M = X.transpose * A * (X.transpose)⁻¹ ∧ M.trace = A.trace ∧ M.det = A.det := by
  intro A M
  have h : M * X.transpose = X.transpose * A :=
    (actual29_comparison rB dB ref moving u X rX).1
  have ht : X.transpose.det = 1 := by rw [Matrix.det_transpose, hX]
  have hu : IsUnit X.transpose.det := ht.symm ▸ isUnit_one
  have hc : M = X.transpose * A * (X.transpose)⁻¹ := by
    rw [← h, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
  refine ⟨hc, ?_, ?_⟩
  · rw [hc, Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  · simpa only [Matrix.det_mul, ht, mul_one, one_mul] using congrArg Matrix.det h
end Q484.Crystal
