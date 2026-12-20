import Q484.CrystalFull.TransportAvoidKernelIdentify
namespace Q484.Crystal
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2500000
theorem transport_vertical_match (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p q : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p) (hq : tracePullEval A β q)
    (W : WeierstrassCurve.Affine k)
    (f f' : pdAffineIntersection W →ₐ[k] E.toAffine.FunctionField)
    (hx : f (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobX W)) =
      f' (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobX W)))
    (hy : f (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W)) =
      f' (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W)))
    {B X U V : Type u} [CommRing B] [CommRing X] [CommRing U] [CommRing V]
    [Algebra B X] [Algebra k B] [Algebra k X] [IsScalarTower k B X]
    [Algebra B (pdAffineIntersection W)] (d : B) [IsLocalization.Away d X]
    (F H : X →ₐ[k] E.toAffine.FunctionField) (hF : Function.Injective F)
    (ef : ∀ b, F (algebraMap B X b) = f (algebraMap B (pdAffineIntersection W) b))
    (eh : ∀ b, H (algebraMap B X b) = f' (algebraMap B (pdAffineIntersection W) b))
    (s : Fin 2 → B) (t : Fin 2 → U) (w : Fin 2 → V) (g : U →+* X) (j : V →+* X)
    (ht : ∀ i, F (g (t i)) = p (f (algebraMap B (pdAffineIntersection W) (s i))))
    (hw : ∀ i, H (j (w i)) = q (f' (algebraMap B (pdAffineIntersection W) (s i)))) :
    ∀ i, g (t i) = j (w i) := by
  have he := transport_vertical_identify W f f' hx hy
  subst f'
  exact transport_vertical_unique E A β p q hp hq d F H hF
    (fun b => (ef b).trans (eh b).symm)
    (fun i => f (algebraMap B (pdAffineIntersection W) (s i))) (g ∘ t) (j ∘ w) ht hw
#print axioms transport_vertical_match
end Q484.Crystal
