import Q484.CrystalFull.TransportAvoidKernelLocalPair
namespace Q484.Crystal
open Polynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2400000
theorem transport_vertical_identify (W : WeierstrassCurve.Affine k)
    (f g : pdAffineIntersection W →ₐ[k] K)
    (hx : f (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobX W)) =
      g (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobX W)))
    (hy : f (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W)) =
      g (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W))) : f = g := by
  apply transport_vertical_ext (traceFrobY W)
  let i := IsScalarTower.toAlgHom k W.CoordinateRing (pdAffineIntersection W)
  let P := W.polynomial
  let a : AdjoinRoot P →ₐ[k] K := f.comp i
  let b : AdjoinRoot P →ₐ[k] K := g.comp i
  have e : a.comp (AdjoinRoot.ofAlgHom k P) = b.comp (AdjoinRoot.ofAlgHom k P) :=
    Polynomial.algHom_ext hx
  have h (p : k[X]) : a (AdjoinRoot.of P p) = b (AdjoinRoot.of P p) := DFunLike.congr_fun e p
  have hy' : a (AdjoinRoot.root P) = b (AdjoinRoot.root P) := hy
  change ∀ z : AdjoinRoot P, a z = b z
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
      exact congrArg₂ (· * ·) (h c) (congrArg (· ^ n) hy')
#print axioms transport_vertical_identify
end Q484.Crystal
