import Q484.CrystalFull.TransportPlaneBase
namespace Q484.Crystal
open MvPolynomial
universe u
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1400000

theorem transport_torsor_polys24 {O : Type u} [CommRing O]
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
    (b : pdInfinityRing A) (e d : A.CoordinateRing) :
    ∃ v : Fin 4 → MvPolynomial (Fin 2) O, ∀ (R : Type u) [CommRing R] [Algebra O R],
      let W := A.map (algebraMap O R)
      eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
        (MvPolynomial.map (algebraMap O R) (v 0)) = traceFrobZ W ∧
      eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
        (MvPolynomial.map (algebraMap O R) (v 1)) = (traceCurveExtension A R).infinity b ∧
      eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
        (MvPolynomial.map (algebraMap O R) (v 2)) =
          traceFrobY W * (traceCurveExtension A R).affine e ∧
      eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
        (MvPolynomial.map (algebraMap O R) (v 3)) = (traceCurveExtension A R).affine d := by
  obtain ⟨aP,haP⟩ := transport_plane_infinity A (traceFrobZ A)
  obtain ⟨bP,hbP⟩ := transport_plane_infinity A b
  obtain ⟨cP,hcP⟩ := transport_plane_affine A (traceFrobY A * e)
  obtain ⟨dP,hdP⟩ := transport_plane_affine A d
  refine ⟨![aP,bP,cP,dP],?_⟩
  intro R _ _ W
  refine ⟨?_,?_,?_,?_⟩
  · exact (transport_plane_infinity_base R A aP).symm.trans
      ((congrArg (traceCurveExtension A R).infinity haP).trans (traceCurveExtension A R).z)
  · exact (transport_plane_infinity_base R A bP).symm.trans
      (congrArg (traceCurveExtension A R).infinity hbP)
  · refine (transport_plane_affine_base R A cP).symm.trans
      ((congrArg (traceCurveExtension A R).affine hcP).trans ?_)
    rw [map_mul,(traceCurveExtension A R).y]
  · exact (transport_plane_affine_base R A dP).symm.trans
      (congrArg (traceCurveExtension A R).affine hdP)
#print axioms transport_torsor_polys24
end Q484.Crystal
