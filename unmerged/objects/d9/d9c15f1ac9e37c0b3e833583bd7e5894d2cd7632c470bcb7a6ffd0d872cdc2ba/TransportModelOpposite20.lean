import Mathlib

namespace Q484.CrystalFull
universe u

theorem pdModelOpposite20 {R D M : Type u} [CommRing R] [CommRing D] [Algebra R D]
    [AddCommGroup M] [Module R M] [Module D M] [IsScalarTower R D M] :
    ∃ (_ : Module Dᵐᵒᵖ M) (_ : IsCentralScalar D M), Nonempty (IsScalarTower R Dᵐᵒᵖ M) := by
  let f : Dᵐᵒᵖ →+* D :=
    { toFun := MulOpposite.unop
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun a b => mul_comm (MulOpposite.unop b) (MulOpposite.unop a) }
  letI : Module Dᵐᵒᵖ M := Module.compHom M f
  letI : IsCentralScalar D M := ⟨fun _ _ => rfl⟩
  refine ⟨inferInstance, inferInstance, ⟨⟨?_⟩⟩⟩
  intro r b x
  change (r • MulOpposite.unop b) • x = r • (MulOpposite.unop b • x)
  exact smul_assoc _ _ _

#print axioms pdModelOpposite20
end Q484.CrystalFull
