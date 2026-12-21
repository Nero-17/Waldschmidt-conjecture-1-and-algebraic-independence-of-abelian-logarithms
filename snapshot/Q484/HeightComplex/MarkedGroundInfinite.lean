import Mathlib

namespace Q484.Height

theorem markedGroundInfinite {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (φ₀ : A →+ B) (sur : Function.Surjective φ₀)
    (originPt : B) (hA : addOrderOf originPt = 0) : Infinite A := by
  haveI : Infinite B := by
    refine ⟨fun h => ?_⟩
    letI := h
    exact (addOrderOf_pos originPt).ne' hA
  exact Infinite.of_surjective φ₀ sur

#print axioms markedGroundInfinite
end Q484.Height
