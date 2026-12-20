import Q484.CrystalFull.TransportAvoidKernelDense
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2800000
theorem transport_vertical_transfer (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B U : Type u} [CommRing B] [CommRing U] [Algebra B U] (ρ : B →+* k)
    (W : WeierstrassCurve.Affine B) [Algebra W.CoordinateRing U] [IsScalarTower B W.CoordinateRing U]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (S Y : Bool → U) (hx : S false = pdLocX W U) (hy : S true = pdLocY W U)
    (h : TraceOpenPullback S ρ Y E E β)
    {Z : Type u} [CommRing Z] (a : U →+* Z)
    (j : Z →+* E.toAffine.FunctionField)
    (hf : ∀ b, j (a (algebraMap B U b)) = algebraMap k E.toAffine.FunctionField (ρ b))
    (hs : ∀ b, j (a (S b)) = traceFormulaCoords E.toAffine b)
    (c : B) (V : WeierstrassCurve.Affine k)
    (f : pdAffineIntersection V →ₐ[k] E.toAffine.FunctionField)
    (fx : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) = traceGenericX E.toAffine)
    (fy : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) =
      traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField (ρ c))
    (x y t z : Z)
    (x0 : x = a (Y false)) (y0 : y = a (Y true) - a (algebraMap B U c))
    (t0 : t = x * z) (z0 : y * z = 1) :
    j x = p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V))) ∧
    j y = p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V))) ∧
    j t = p (f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobT V))) ∧
    j z = p (f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V))) := by
  have he := transport_vertical_dense E A β p hp ρ W d S Y hx hy h (j.comp a) hf (funext hs)
  have gx : j (a (Y false)) = p (traceGenericX E.toAffine) := he false
  have gy : j (a (Y true)) = p (traceGenericY E.toAffine) := he true
  have ex : j x = p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V))) := by
    rw [x0,gx,fx]
  have ey : j y = p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V))) := by
    rw [y0,map_sub,gy,hf,fy,map_sub,p.commutes]
  have az : algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V) *
      algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V) = 1 :=
    (pdOverlapIso_coordinates V).2.2.2
  have at' : algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobT V) =
      algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V) *
      algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V) :=
    (pdOverlapIso_coordinates V).2.2.1
  have ez := congrArg j z0
  rw [map_mul,ey,map_one] at ez
  have bz := congrArg p (congrArg f az)
  rw [map_mul,map_mul,map_one,map_one] at bz
  have eq := (eq_inv_of_mul_eq_one_right ez).trans (eq_inv_of_mul_eq_one_right bz).symm
  refine ⟨ex,ey,?_,eq⟩
  rw [t0,map_mul,ex,eq,at',map_mul,map_mul]
#print axioms transport_vertical_transfer
end Q484.Crystal
