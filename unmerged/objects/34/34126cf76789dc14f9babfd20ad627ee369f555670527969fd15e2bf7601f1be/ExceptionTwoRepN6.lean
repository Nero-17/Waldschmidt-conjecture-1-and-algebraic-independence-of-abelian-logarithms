import Mathlib

namespace Q484.Crystal

variable {K D E : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    [AddCommGroup E] [Module K E] [Module ℚ E] [IsScalarTower ℚ K E]

noncomputable def exceptionTwoRepN6 (w : Module.Basis (Fin 2) K E)
    (ρ : D →ₐ[ℚ] Module.End K E) : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K :=
  ((LinearMap.toMatrixAlgEquiv w).toAlgHom.restrictScalars ℚ).comp ρ

theorem exceptionTwoRepN6_apply (w : Module.Basis (Fin 2) K E)
    (ρ : D →ₐ[ℚ] Module.End K E) (d : D) :
    exceptionTwoRepN6 w ρ d = LinearMap.toMatrix w w (ρ d) := rfl

#print axioms exceptionTwoRepN6_apply
end Q484.Crystal
