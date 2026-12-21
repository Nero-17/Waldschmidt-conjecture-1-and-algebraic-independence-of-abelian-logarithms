import Mathlib

namespace Q484.AddGauss

open UniformSpace

theorem n7_dense_algebraic_completion (K E : Type*) [NontriviallyNormedField K]
    [NormedField E] [NormedAlgebra K E] [Algebra.IsAlgebraic K E] :
    Dense {z : Completion E | IsAlgebraic K z} := by
  have hd : DenseRange ((↑) : E → Completion E) := Completion.denseRange_coe
  have hd' : Dense (Set.range ((↑) : E → Completion E)) := hd
  apply hd'.mono
  rintro _ ⟨x, rfl⟩
  have hx : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact (hx.map (IsScalarTower.toAlgHom K E (Completion E))).isAlgebraic

end Q484.AddGauss
