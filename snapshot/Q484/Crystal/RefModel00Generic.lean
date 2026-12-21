import Q484.Crystal.RefModel00Chart
open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

def refModel00Generic {M : Type u} [Category.{v} M]
    {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]
    (BV : ValuationSubring L) (lift : L →+* K)
    (dr : Mᵒᵖ ⥤ ModuleCat.{0} k)
    (model : ∀ W : WeierstrassCurve.Affine BV, W.IsElliptic → M)
    (frame : ∀ W h, dr.obj (Opposite.op (model W h)) ≃ₗ[k] (k × k))
    (W : WeierstrassCurve.Affine BV) (h : W.IsElliptic) (E : WeierstrassCurve.Affine K)
    (he : W.map (lift.comp BV.toSubring.subtype) = E) :
    (dr ⋙ specialN7Extend k K).obj (Opposite.op (model W h)) ≃ₗ[K]
      (curveCech K E.CoordinateRing (pdInfinityRing E) (pdAffineIntersection E)).homology := by
  subst E
  letI : W.IsElliptic := h
  exact refModel00Chart dr (model W h) (frame W h) (W.map (lift.comp BV.toSubring.subtype))

#print axioms refModel00Generic
end
end Q484.Crystal.NeroFirstCopy
