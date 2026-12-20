import Q484.CrystalFull.TransportPlaneZero
namespace Q484.Crystal
open Polynomial
universe u
variable {R : Type u} [CommRing R]
section
variable {S : Type u} [CommRing S] [Algebra R S]
set_option maxHeartbeats 1600000

theorem transport_plane_kernel (sur : Function.Surjective (algebraMap R S))
    (F : R[X][X]) (G : S[X][X]) (eq : F.map (mapRingHom (algebraMap R S)) = G)
    (f : AdjoinRoot F →ₐ[R] AdjoinRoot G)
    (hx : f (AdjoinRoot.of F X) = AdjoinRoot.of G X)
    (hy : f (AdjoinRoot.root F) = AdjoinRoot.root G)
    (z : AdjoinRoot F) (hz : f z = 0) :
    ∃ p : MvPolynomial (Fin 2) R, MvPolynomial.eval₂ (algebraMap R (AdjoinRoot F))
      ![AdjoinRoot.of F X,AdjoinRoot.root F] p = z ∧ MvPolynomial.map (algebraMap R S) p = 0 := by
  refine transport_plane_zero _ sur F G eq f.toRingHom ?_ hy z hz
  intro a
  change f (AdjoinRoot.of F a) = AdjoinRoot.of G (a.map (algebraMap R S))
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,map_mul,map_pow,hx,map_mul,map_pow]
    exact congrArg (fun b => b * AdjoinRoot.of G X ^ n) (f.commutes r)

end
variable (W : WeierstrassCurve.Affine R) (S : Type u) [CommRing S] [Algebra R S]

theorem transport_plane_affine_kernel (sur : Function.Surjective (algebraMap R S))
    (z : W.CoordinateRing) (hz : (traceCurveExtension W S).affine z = 0) :
    ∃ p : MvPolynomial (Fin 2) R, MvPolynomial.eval₂ (algebraMap R W.CoordinateRing)
      ![traceFrobX W,traceFrobY W] p = z ∧ MvPolynomial.map (algebraMap R S) p = 0 := by
  refine transport_plane_kernel sur W.polynomial (W.map (algebraMap R S)).polynomial ?_
    (traceCurveExtension W S).affine (traceCurveExtension W S).x (traceCurveExtension W S).y z hz
  simp [WeierstrassCurve.Affine.polynomial,WeierstrassCurve.Affine.map]

theorem transport_plane_infinity_kernel (sur : Function.Surjective (algebraMap R S))
    (z : pdInfinityRing W) (hz : (traceCurveExtension W S).infinity z = 0) :
    ∃ p : MvPolynomial (Fin 2) R, MvPolynomial.eval₂ (algebraMap R (pdInfinityRing W))
      ![traceFrobT W,traceFrobZ W] p = z ∧ MvPolynomial.map (algebraMap R S) p = 0 := by
  refine transport_plane_kernel sur (pdInfinityPolynomial W)
    (pdInfinityPolynomial (W.map (algebraMap R S))) ?_ (traceCurveExtension W S).infinity
    (traceCurveExtension W S).t (traceCurveExtension W S).z z hz
  simp [pdInfinityPolynomial,WeierstrassCurve.Affine.map]

end Q484.Crystal
