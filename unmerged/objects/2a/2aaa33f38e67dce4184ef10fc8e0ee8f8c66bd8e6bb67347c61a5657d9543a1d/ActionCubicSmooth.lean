import Q484.HeightFull.VectorCubicClosed

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry

theorem actionCubicSmooth {K : Type} [Field K] {a b : K}
    {X : Over (Spec (.of K))} [Smooth X.hom] (e : X ≅ vectorCubic a b) :
    Smooth (vectorCubic a b).hom := by
  haveI : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  rw [← Over.w e.inv]
  infer_instance

#print axioms actionCubicSmooth
end Q484.HeightFull
