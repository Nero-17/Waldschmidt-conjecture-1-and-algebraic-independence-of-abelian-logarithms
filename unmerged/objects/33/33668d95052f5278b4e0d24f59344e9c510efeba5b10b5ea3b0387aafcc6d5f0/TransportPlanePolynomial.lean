import Q484.Crystal.TraceTransportAffineRows
namespace Q484.Crystal
open Polynomial
variable {R : Type*} [CommRing R]

theorem transport_plane_polynomial (F : R[X][X]) (z : AdjoinRoot F) :
    ∃ p : MvPolynomial (Fin 2) R, MvPolynomial.eval₂ (algebraMap R (AdjoinRoot F))
      ![AdjoinRoot.of F X,AdjoinRoot.root F] p = z := by
  let f := MvPolynomial.eval₂Hom (algebraMap R (AdjoinRoot F))
    ![AdjoinRoot.of F X,AdjoinRoot.root F]
  change ∃ p, f p = z
  have x : f (MvPolynomial.X 0) = AdjoinRoot.of F X := by simp [f]
  have y : f (MvPolynomial.X 1) = AdjoinRoot.root F := by simp [f]
  have coeff (a : R[X]) : ∃ p, f p = AdjoinRoot.of F a := by
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := hb
      exact ⟨p+q, by rw [map_add,hp,hq,map_add]⟩
    | monomial n r =>
      refine ⟨MvPolynomial.C r * MvPolynomial.X 0 ^ n,?_⟩
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,x,map_mul,map_pow]
      have h : f (MvPolynomial.C r) = algebraMap R (AdjoinRoot F) r := by simp [f]
      rw [h]
      rfl
  induction z using AdjoinRoot.induction_on with
  | ih a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := hb
      exact ⟨p+q, by rw [map_add,hp,hq,map_add]⟩
    | monomial n r =>
      obtain ⟨p,hp⟩ := coeff r
      refine ⟨p * MvPolynomial.X 1 ^ n,?_⟩
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,hp,y,map_mul,map_pow,AdjoinRoot.mk_X]
      rfl

variable (W : WeierstrassCurve.Affine R)
theorem transport_plane_affine (z : W.CoordinateRing) :
    ∃ p : MvPolynomial (Fin 2) R, MvPolynomial.eval₂ (algebraMap R W.CoordinateRing)
      ![traceFrobX W,traceFrobY W] p = z :=
  transport_plane_polynomial W.polynomial z

theorem transport_plane_infinity (z : pdInfinityRing W) :
    ∃ p : MvPolynomial (Fin 2) R, MvPolynomial.eval₂ (algebraMap R (pdInfinityRing W))
      ![traceFrobT W,traceFrobZ W] p = z :=
  transport_plane_polynomial (pdInfinityPolynomial W) z

#print axioms transport_plane_affine
#print axioms transport_plane_infinity
end Q484.Crystal
