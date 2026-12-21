import Mathlib
namespace Q484.Crystal
theorem actual29_comparison
    {K R C Y : Type*} [Field K] [AddCommGroup R] [Module K R]
    [AddCommGroup C] [Module K C] [AddCommGroup Y] [Module K Y]
    (rB : Module.Basis (Fin 2) K R) (dB : Module.Basis (Fin 2) K Y)
    (ref : C ≃ₗ[K] R) (moving : C ≃ₗ[K] Y) (u : Module.End K C)
    (X : Matrix (Fin 2) (Fin 2) K)
    (rX : X.transpose = LinearMap.toMatrix rB dB (ref.symm.trans moving).toLinearMap) :
    let A := LinearMap.toMatrix rB rB
      (ref.toLinearMap.comp (u.comp ref.symm.toLinearMap))
    let M := LinearMap.toMatrix dB dB
      (moving.toLinearMap.comp (u.comp moving.symm.toLinearMap))
    M * X.transpose = X.transpose * A ∧ X * M.transpose = A.transpose * X := by
  intro A M
  have h : M * X.transpose = X.transpose * A := by
    dsimp only [M, A]
    rw [rX, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    congr 1
    ext x
    simp
  refine ⟨h, ?_⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose h
end Q484.Crystal
