import Q484.CrystalFull.TransportPlaneBase
import Q484.CrystalFull.TransportFractionEventual
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R S U X : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing X]
set_option maxHeartbeats 2000000

theorem transport_fraction_base {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [Algebra A U] [Algebra B X] [Algebra S X] [IsScalarTower S B X]
    (f : A →ₐ[R] B) (d : A) (e : B) (he : f d = e)
    [IsLocalization.Away d U] [IsLocalization.Away e X] :
    ∃ F : U →+* X, (∀ z, F (algebraMap A U z) = algebraMap B X (f z)) ∧
      ∀ z, F (algebraMap A U (algebraMap R A z)) = algebraMap S X (algebraMap R S z) := by
  have hu : IsUnit ((algebraMap B X).comp f.toRingHom d) := by
    change IsUnit (algebraMap B X (f d))
    rw [he]
    exact IsLocalization.Away.algebraMap_isUnit e
  let F : U →+* X := IsLocalization.Away.lift d hu
  have hf (z : A) : F (algebraMap A U z) = algebraMap B X (f z) :=
    IsLocalization.Away.lift_eq d hu z
  refine ⟨F,hf,fun z => ?_⟩
  rw [hf,f.commutes,IsScalarTower.algebraMap_apply R S B,← IsScalarTower.algebraMap_apply S B X]

theorem transport_fraction_affine_base (π : R →+* S) (W : WeierstrassCurve.Affine R)
    [Algebra W.CoordinateRing U] [Algebra (W.map π).CoordinateRing X] [Algebra S X]
    [IsScalarTower S (W.map π).CoordinateRing X]
    (D : MvPolynomial (Fin 2) R) (d : W.CoordinateRing) (e : (W.map π).CoordinateRing)
    (hd : eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] D = d)
    (he : eval₂ (algebraMap S (W.map π).CoordinateRing) ![traceFrobX (W.map π),traceFrobY (W.map π)]
      (MvPolynomial.map π D) = e)
    [IsLocalization.Away d U] [IsLocalization.Away e X] :
    ∃ F : U →+* X, (∀ z, F (algebraMap W.CoordinateRing U (algebraMap R W.CoordinateRing z)) =
        algebraMap S X (π z)) ∧
      F ∘ algebraMap W.CoordinateRing U ∘ ![traceFrobX W,traceFrobY W] =
        ![algebraMap (W.map π).CoordinateRing X (traceFrobX (W.map π)),algebraMap (W.map π).CoordinateRing X (traceFrobY (W.map π))] := by
  letI := π.toAlgebra
  let f := traceCurveExtension W S
  have eq : f.affine d = e := by
    rw [← hd]
    exact (transport_plane_affine_base S W D).trans he
  obtain ⟨F,hF,hc⟩ := transport_fraction_base (S:=S) (U:=U) (X:=X) f.affine d e eq
  refine ⟨F,hc,?_⟩
  funext i
  fin_cases i
  · exact (hF _).trans (congrArg (algebraMap (W.map π).CoordinateRing X) f.x)
  · exact (hF _).trans (congrArg (algebraMap (W.map π).CoordinateRing X) f.y)
#print axioms transport_fraction_affine_base

theorem transport_fraction_infinity_base (π : R →+* S) (W : WeierstrassCurve.Affine R)
    [Algebra (pdInfinityRing W) U] [Algebra (pdInfinityRing (W.map π)) X] [Algebra S X]
    [IsScalarTower S (pdInfinityRing (W.map π)) X]
    (D : MvPolynomial (Fin 2) R) (d : (pdInfinityRing W)) (e : (pdInfinityRing (W.map π)))
    (hd : eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] D = d)
    (he : eval₂ (algebraMap S (pdInfinityRing (W.map π))) ![traceFrobT (W.map π),traceFrobZ (W.map π)]
      (MvPolynomial.map π D) = e)
    [IsLocalization.Away d U] [IsLocalization.Away e X] :
    ∃ F : U →+* X, (∀ z, F (algebraMap (pdInfinityRing W) U (algebraMap R (pdInfinityRing W) z)) =
        algebraMap S X (π z)) ∧
      F ∘ algebraMap (pdInfinityRing W) U ∘ ![traceFrobT W,traceFrobZ W] =
        ![algebraMap (pdInfinityRing (W.map π)) X (traceFrobT (W.map π)),algebraMap (pdInfinityRing (W.map π)) X (traceFrobZ (W.map π))] := by
  letI := π.toAlgebra
  let f := traceCurveExtension W S
  have eq : f.infinity d = e := by
    rw [← hd]
    exact (transport_plane_infinity_base S W D).trans he
  obtain ⟨F,hF,hc⟩ := transport_fraction_base (S:=S) (U:=U) (X:=X) f.infinity d e eq
  refine ⟨F,hc,?_⟩
  funext i
  fin_cases i
  · exact (hF _).trans (congrArg (algebraMap (pdInfinityRing (W.map π)) X) f.t)
  · exact (hF _).trans (congrArg (algebraMap (pdInfinityRing (W.map π)) X) f.z)
#print axioms transport_fraction_infinity_base

end Q484.Crystal

