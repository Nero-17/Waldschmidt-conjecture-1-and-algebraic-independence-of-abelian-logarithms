import Q484.Crystal.ExceptionMapTransportN6

namespace Q484.Crystal

variable {K D E H : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    [AddCommGroup E] [Module K E] [Module ℚ E] [IsScalarTower ℚ K E]
    [AddCommGroup H] [Module K H] [Module ℚ H] [IsScalarTower ℚ K H]

noncomputable def exceptionMapOriginN6 (e : E ≃ₗ[K] H)
    (ρ : D →ₐ[ℚ] Module.End K E) : D →ₗ[ℚ] Module.End K H where
  toFun d := e.toLinearMap.comp ((ρ d).comp e.symm.toLinearMap)
  map_add' a b := by
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c d := by
    rw [map_smul, RingHom.id_apply, ← IsScalarTower.algebraMap_smul K c (ρ d),
      ← IsScalarTower.algebraMap_smul K c, LinearMap.smul_comp, LinearMap.comp_smul]

theorem exceptionMapOriginN6_return (w : Module.Basis (Fin 2) K E)
    (e : E ≃ₗ[K] H) (ρ : D →ₐ[ℚ] Module.End K E) (d : D) :
    exceptionMapTransportN6 w e (exceptionMapOriginN6 e ρ) d =
      LinearMap.toMatrix w w (ρ d) := by
  rw [exceptionMapTransportN6_apply]
  congr 1
  ext x
  change e.symm (e (ρ d (e.symm (e x)))) = ρ d x
  simp

#print axioms exceptionMapOriginN6_return
end Q484.Crystal
