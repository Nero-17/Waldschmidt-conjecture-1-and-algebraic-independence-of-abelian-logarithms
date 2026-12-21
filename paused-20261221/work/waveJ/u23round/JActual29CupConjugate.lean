import JActual29Conjugate
import Q484.Crystal.ExceptionCrystalAction
namespace Q484.Crystal
theorem actual29_cup_conjugate
    {K R C Y : Type} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
    [AddCommGroup C] [Module K C] [AddCommGroup Y] [Module K Y]
    (rB : Module.Basis (Fin 2) K R) (dB : Module.Basis (Fin 2) K Y)
    (ref : C ≃ₗ[K] R) (moving : C ≃ₗ[K] Y) (u : Module.End K C)
    (X : Matrix (Fin 2) (Fin 2) K)
    (cup : Y →ₗ[K] Y →ₗ[K] K) (alt : ∀ z, cup z z = 0)
    (target : cup (dB 0) (dB 1) = 1)
    (norm : cup (moving (ref.symm (rB 0))) (moving (ref.symm (rB 1))) = 1)
    (rX : X.transpose = LinearMap.toMatrix rB dB (ref.symm.trans moving).toLinearMap) :
    let A := LinearMap.toMatrix rB rB
      (ref.toLinearMap.comp (u.comp ref.symm.toLinearMap))
    let M := LinearMap.toMatrix dB dB
      (moving.toLinearMap.comp (u.comp moving.symm.toLinearMap))
    M = X.transpose * A * (X.transpose)⁻¹ ∧ M.trace = A.trace ∧ M.det = A.det := by
  have hX : X.det = 1 := by
    rw [← Matrix.det_transpose, rX]
    exact (exceptionCrystalAction rB dB ref moving (fun _ : Unit => u)
      cup alt target norm).1
  exact actual29_conjugate rB dB ref moving u X hX rX
end Q484.Crystal
