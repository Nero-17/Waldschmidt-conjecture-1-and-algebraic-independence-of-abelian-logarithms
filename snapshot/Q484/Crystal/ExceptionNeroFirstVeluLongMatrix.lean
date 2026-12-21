import Q484.Crystal.ExceptionNeroFirstVeluMatrixLift
import Q484.Crystal.ExceptionNeroFirstVeluLongDF

namespace Q484.Crystal.NeroFirstCopy
open Module

variable {F k E T : Type} [Field F] [CharZero F] [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup T] [Module k T]

theorem firstVeluLongMatrix (τ : F →+* k) (j : Fin 4) (a₂ b₂ a S N c : F)
    (hc : c = S/a + b₂/3*a - N/a*(a₂/3))
    (f : Basis (Fin 2) k T) (d : Basis (Fin 2) k E) (q : T →ₗ[k] E)
    (ω : q (f 0) = τ a • d 0)
    (η : q (f 1 + τ (b₂/3) • f 0) =
      τ c • d 0 + τ (N/a) • (d 1 + τ (a₂/3) • d 0)) :
    (LinearMap.toMatrix f d q).transpose =
      ((firstQuotientScale j : F) • firstVeluMatrixLift j a S N).map τ := by
  apply firstVeluMatrixLift_transpose τ j a S N f d q ω
  rw [map_add, map_smul, ω, hc, map_sub, map_add, map_mul, map_mul] at η
  rw [eq_sub_iff_add_eq.mpr η]
  module

#print axioms firstVeluLongMatrix
end Q484.Crystal.NeroFirstCopy
