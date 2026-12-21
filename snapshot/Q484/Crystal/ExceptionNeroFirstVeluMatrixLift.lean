import Q484.Crystal.ExceptionNeroFirstQuotientAction

namespace Q484.Crystal.NeroFirstCopy
open Matrix Module

variable {F : Type} [Field F]

noncomputable def firstVeluMatrixLift (j : Fin 4) (a S N : F) : Matrix (Fin 2) (Fin 2) F :=
  (firstQuotientScale j : F)⁻¹ • !![a,0;S/a,N/a]

theorem firstVeluMatrixLift_zero (j : Fin 4) (a S N : F) :
    firstVeluMatrixLift j a S N 0 1 = 0 := by
  simp [firstVeluMatrixLift]

variable [CharZero F]

theorem firstVeluMatrixLift_scale (j : Fin 4) (a S N : F) :
    (firstQuotientScale j : F) • firstVeluMatrixLift j a S N = !![a,0;S/a,N/a] := by
  have h : (firstQuotientScale j : F) ≠ 0 := by
    fin_cases j <;> norm_num [firstQuotientScale]
  unfold firstVeluMatrixLift
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem firstVeluMatrixLift_transpose {k E T : Type} [Field k]
    [AddCommGroup E] [Module k E] [AddCommGroup T] [Module k T]
    (τ : F →+* k) (j : Fin 4) (a S N : F)
    (f : Basis (Fin 2) k T) (d : Basis (Fin 2) k E) (q : T →ₗ[k] E)
    (ω : q (f 0) = τ a • d 0)
    (η : q (f 1) = τ (S/a) • d 0 + τ (N/a) • d 1) :
    (LinearMap.toMatrix f d q).transpose =
      ((firstQuotientScale j : F) • firstVeluMatrixLift j a S N).map τ := by
  rw [firstVeluMatrixLift_scale]
  ext i r
  fin_cases i <;> fin_cases r <;>
    simp [Matrix.transpose_apply, LinearMap.toMatrix_apply, ω, η, Finsupp.single_apply]

#print axioms firstVeluMatrixLift_zero
#print axioms firstVeluMatrixLift_scale
#print axioms firstVeluMatrixLift_transpose
end Q484.Crystal.NeroFirstCopy
