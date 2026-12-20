import Q484.CrystalFull.TransportAvoidKernelSpecialMaps
namespace Q484.Crystal
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2500000

theorem transport_vertical_unique (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p q : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p) (hq : tracePullEval A β q)
    {B X : Type u} [CommRing B] [CommRing X] [Algebra B X] [Algebra k B] [Algebra k X]
    [IsScalarTower k B X] (d : B) [IsLocalization.Away d X]
    (F H : X →ₐ[k] E.toAffine.FunctionField) (hF : Function.Injective F)
    (h : ∀ b, F (algebraMap B X b) = H (algebraMap B X b))
    (s : Fin 2 → E.toAffine.FunctionField) (t w : Fin 2 → X)
    (ht : ∀ i, F (t i) = p (s i)) (hw : ∀ i, H (w i) = q (s i)) :
    ∀ i, t i = w i := by
  letI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  have eq := trace_formula_unique A β p q hp hq
  have e := transport_vertical_ext d F H h
  intro i
  apply hF
  rw [ht,eq,e,hw]
#print axioms transport_vertical_unique
end Q484.Crystal
