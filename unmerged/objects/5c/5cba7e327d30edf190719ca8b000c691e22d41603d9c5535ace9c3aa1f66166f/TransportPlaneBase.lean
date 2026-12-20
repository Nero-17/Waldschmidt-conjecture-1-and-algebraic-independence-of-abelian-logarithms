import Q484.CrystalFull.TransportPlaneKernel
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

theorem transport_plane_base {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (f : A →ₐ[R] B) (x y : A) (p : MvPolynomial (Fin 2) R) :
    f (eval₂ (algebraMap R A) ![x,y] p) =
      eval₂ (algebraMap S B) ![f x,f y] (MvPolynomial.map (algebraMap R S) p) := by
  change f (eval₂Hom (algebraMap R A) ![x,y] p) =
      eval₂Hom (algebraMap S B) ![f x,f y] (MvPolynomial.map (algebraMap R S) p)
  induction p using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R S B]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    fin_cases i <;> simp

variable (W : WeierstrassCurve.Affine R)
theorem transport_plane_affine_base (p : MvPolynomial (Fin 2) R) :
    (traceCurveExtension W S).affine
      (eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] p) =
    eval₂ (algebraMap S (W.map (algebraMap R S)).CoordinateRing)
      ![traceFrobX (W.map (algebraMap R S)),traceFrobY (W.map (algebraMap R S))]
      (MvPolynomial.map (algebraMap R S) p) := by
  rw [transport_plane_base S,(traceCurveExtension W S).x,(traceCurveExtension W S).y]

theorem transport_plane_infinity_base (p : MvPolynomial (Fin 2) R) :
    (traceCurveExtension W S).infinity
      (eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] p) =
    eval₂ (algebraMap S (pdInfinityRing (W.map (algebraMap R S))))
      ![traceFrobT (W.map (algebraMap R S)),traceFrobZ (W.map (algebraMap R S))]
      (MvPolynomial.map (algebraMap R S) p) := by
  rw [transport_plane_base S,(traceCurveExtension W S).t,(traceCurveExtension W S).z]

end Q484.Crystal
