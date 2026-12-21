import Q484.Crystal.ExceptionNeroIntegerRows
import Q484.Crystal.ExceptionNeroGround

namespace Q484.Crystal
open Q484.Stopping

theorem exceptionNeroGateRows {E I J P : Type} [Field E] [Algebra E ℂ]
    [Fintype J] [Fintype P]
    (ι : (I → E) →ₗ[E] (I → ℂ)) (F : Set (J → ℤ))
    (R : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (r : (I → E) →ₗ[E] (J → E))
    (hr : ∀ v j, R (ι v) j = algebraMap E ℂ (r v j))
    (β : P → ℂ) (ind : LinearIndependent E β) (V : P → I → E)
    (h : R (∑ j, β j • ι (V j)) ∈ equationSpace ℂ F) :
    ∀ j, R (ι (V j)) ∈ equationSpace ℂ F := by
  obtain ⟨_, ρ, a, rows, compat⟩ := exceptionNeroIntegerRowsComap ι F R r hr
  exact (exceptionNeroGround ι ((equationSpace ℂ F).comap R) ρ a rows compat β ind V).mp h

#print axioms exceptionNeroGateRows
end Q484.Crystal
