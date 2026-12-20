import Q484.CrystalFull.TransportTorsorPolys24
namespace Q484.Crystal
open MvPolynomial
universe u
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1400000

theorem transport_torsor_eval24 {O S R : Type u} [CommRing O] [CommRing S] [CommRing R]
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
    (b : pdInfinityRing A) (e d : A.CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) O) (f : O →+* S) (ρ : S →+* R) :
    letI : Algebra O R := (ρ.comp f).toAlgebra
    let W := A.map (algebraMap O R)
    eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
      (MvPolynomial.map (algebraMap O R) (v 0)) = traceFrobZ W ∧
    eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
      (MvPolynomial.map (algebraMap O R) (v 1)) = (traceCurveExtension A R).infinity b ∧
    eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
      (MvPolynomial.map (algebraMap O R) (v 2)) =
        traceFrobY W * (traceCurveExtension A R).affine e ∧
    eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
      (MvPolynomial.map (algebraMap O R) (v 3)) = (traceCurveExtension A R).affine d →
    eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
      (MvPolynomial.map ρ (MvPolynomial.map f (v 0))) = traceFrobZ W ∧
    eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
      (MvPolynomial.map ρ (MvPolynomial.map f (v 1))) = (traceCurveExtension A R).infinity b ∧
    eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
      (MvPolynomial.map ρ (MvPolynomial.map f (v 2))) =
        traceFrobY W * (traceCurveExtension A R).affine e ∧
    eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
      (MvPolynomial.map ρ (MvPolynomial.map f (v 3))) = (traceCurveExtension A R).affine d := by
  intro alg W h
  simp only [MvPolynomial.map_map]
  exact h
#print axioms transport_torsor_eval24
end Q484.Crystal
