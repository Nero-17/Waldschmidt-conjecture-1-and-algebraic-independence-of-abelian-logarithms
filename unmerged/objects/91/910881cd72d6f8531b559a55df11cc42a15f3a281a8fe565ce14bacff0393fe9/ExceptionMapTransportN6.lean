import Mathlib

namespace Q484.Crystal

variable {K D E H : Type} [Field K] [CharZero K] [AddCommGroup D] [Module ℚ D]
  [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H] [Module ℚ H] [IsScalarTower ℚ K H]

noncomputable def exceptionMapTransportN6 (w : Module.Basis (Fin 2) K E)
    (e : E ≃ₗ[K] H) (u : D →ₗ[ℚ] Module.End K H) :
    D →ₗ[ℚ] Matrix (Fin 2) (Fin 2) K where
  toFun d := LinearMap.toMatrix w w (e.symm.toLinearMap.comp ((u d).comp e.toLinearMap))
  map_add' a b := by
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add, map_add]
  map_smul' c d := by
    rw [map_smul, RingHom.id_apply, ← IsScalarTower.algebraMap_smul K c (u d), ← IsScalarTower.algebraMap_smul K c]
    rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul]

theorem exceptionMapTransportN6_apply (w : Module.Basis (Fin 2) K E)
    (e : E ≃ₗ[K] H) (u : D →ₗ[ℚ] Module.End K H) (d : D) :
    exceptionMapTransportN6 w e u d =
      LinearMap.toMatrix w w (e.symm.toLinearMap.comp ((u d).comp e.toLinearMap)) := rfl

#print axioms exceptionMapTransportN6
end Q484.Crystal

