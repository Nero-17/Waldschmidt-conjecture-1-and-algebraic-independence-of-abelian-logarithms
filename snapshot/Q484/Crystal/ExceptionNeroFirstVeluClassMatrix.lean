import Q484.Crystal.ExceptionNeroFirstVeluPullbackClass
import Q484.Crystal.ExceptionNeroFirstVeluMatrixLift

namespace Q484.Crystal.NeroFirstCopy
open Module

theorem firstVeluClassMatrix {F k E T : Type} [Field F] [CharZero F] [Field k]
    {K : Type*} [Field K] [Algebra k K]
    [AddCommGroup E] [Module k E] [AddCommGroup T] [Module k T]
    (τ : F →+* k) (j : Fin 4) (α S : F) (N : ℕ)
    (f : Basis (Fin 2) k T) (d : Basis (Fin 2) k E) (qmap : T →ₗ[k] E)
    (cl : K →ₗ[k] E) (x a target : K) (ea : algebraMap k K (τ α) = a)
    (h₀ : cl 1 = d 0) (h₁ : cl (-x) = d 1)
    (nat₀ : qmap (f 0) = cl a) (nat₁ : qmap (f 1) = cl (-target * a))
    (pull : cl (-target * a) = (τ S / τ α) • cl 1 + ((N : k) / τ α) • cl (-x)) :
    (LinearMap.toMatrix f d qmap).transpose =
      ((firstQuotientScale j : F) • firstVeluMatrixLift j α S (N : F)).map τ := by
  apply firstVeluMatrixLift_transpose τ j α S (N : F) f d qmap
  · rw [nat₀, ← h₀, ← map_smul, Algebra.smul_def, ea, mul_one]
  · rw [nat₁, pull, h₀, h₁, map_div₀, map_div₀, map_natCast]

#print axioms firstVeluClassMatrix
end Q484.Crystal.NeroFirstCopy
