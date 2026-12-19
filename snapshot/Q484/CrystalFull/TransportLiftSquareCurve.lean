import Q484.CrystalFull.TransportLiftSquareNil
namespace Q484.Crystal
open Polynomial
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
set_option maxHeartbeats 1600000

theorem transport_plane_nil (sur : Function.Surjective (algebraMap R S))
    (nil : ∀ z, algebraMap R S z = 0 → IsNilpotent z)
    (F : R[X][X]) (G : S[X][X]) (eq : F.map (mapRingHom (algebraMap R S)) = G)
    (f : AdjoinRoot F →ₐ[R] AdjoinRoot G)
    (hx : f (AdjoinRoot.of F X) = AdjoinRoot.of G X)
    (hy : f (AdjoinRoot.root F) = AdjoinRoot.root G) :
    Function.Surjective f ∧ ∀ z, f z = 0 → IsNilpotent z := by
  refine transport_lift_root_nil (mapRingHom (algebraMap R S))
    (Polynomial.map_surjective _ sur) (transport_lift_poly_nil _ nil) F G eq f.toRingHom ?_ hy
  intro a
  change f (AdjoinRoot.of F a) = AdjoinRoot.of G (a.map (algebraMap R S))
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,map_mul,map_pow,hx,map_mul,map_pow]
    exact congrArg (fun b => b * AdjoinRoot.of G X ^ n) (f.commutes r)

theorem transport_curve_nil (sur : Function.Surjective (algebraMap R S))
    (nil : ∀ z, algebraMap R S z = 0 → IsNilpotent z)
    (W : WeierstrassCurve.Affine R) (f : TraceCurveScalar W S) :
    (Function.Surjective f.affine ∧ ∀ z, f.affine z = 0 → IsNilpotent z) ∧
    (Function.Surjective f.infinity ∧ ∀ z, f.infinity z = 0 → IsNilpotent z) := by
  constructor
  · refine transport_plane_nil sur nil W.polynomial (W.map (algebraMap R S)).polynomial ?_ f.affine f.x f.y
    simp [WeierstrassCurve.Affine.polynomial,WeierstrassCurve.Affine.map]
  · refine transport_plane_nil sur nil (pdInfinityPolynomial W)
      (pdInfinityPolynomial (W.map (algebraMap R S))) ?_ f.infinity f.t f.z
    simp [pdInfinityPolynomial,WeierstrassCurve.Affine.map]
#print axioms transport_curve_nil
end Q484.Crystal
