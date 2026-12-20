import Q484.CrystalFull.TransportPlaneBase
namespace Q484.Crystal
open MvPolynomial
universe u
variable {O S k : Type u} [CommRing O] [CommRing S] [CommRing k] [Algebra O k] [Algebra S k]
    (X : WeierstrassCurve.Affine O) (Y : WeierstrassCurve.Affine S)
    (eq : X.map (algebraMap O k) = Y.map (algebraMap S k))
    (sur : Function.Surjective (algebraMap O k))
include eq sur

theorem transport_open_affine_pair
    (x : (WeierstrassCurve.Affine.CoordinateRing X)) (y : (WeierstrassCurve.Affine.CoordinateRing Y))
    (he : HEq ((traceCurveExtension X k).affine x) ((traceCurveExtension Y k).affine y)) :
    ∃ (P : MvPolynomial (Fin 2) O) (Q : MvPolynomial (Fin 2) S),
      map (algebraMap O k) P = map (algebraMap S k) Q ∧
      (eval₂Hom (algebraMap O (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) P = x ∧ (eval₂Hom (algebraMap S (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) Q = y := by
  obtain ⟨Q,hQ⟩ := transport_plane_affine Y y
  obtain ⟨P,hP⟩ := MvPolynomial.map_surjective _ sur (map (algebraMap S k) Q)
  let a := (eval₂Hom (algebraMap O (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X])
  have eqv (A B : WeierstrassCurve.Affine k) (h : A = B) (T : MvPolynomial (Fin 2) k) :
      HEq ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing A)) ![traceFrobX A,traceFrobY A]) T) ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing B)) ![traceFrobX B,traceFrobY B]) T) := by subst B; rfl
  have hh : (traceCurveExtension X k).affine (x - a P) = 0 := by
    rw [map_sub,sub_eq_zero]
    apply eq_of_heq
    refine he.trans ?_
    rw [← hQ]
    change HEq ((traceCurveExtension Y k).affine (eval₂ _ _ Q))
      ((traceCurveExtension X k).affine (eval₂ (algebraMap O (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X] P))
    rw [transport_plane_affine_base,transport_plane_affine_base,hP]
    exact eqv _ _ eq.symm _
  obtain ⟨T,hT,ht⟩ := transport_plane_affine_kernel X k sur _ hh
  refine ⟨T+P,Q,by rw [map_add,ht,zero_add,hP],?_,hQ⟩
  change a (T+P) = x
  rw [map_add,show a T = x - a P from hT,sub_add_cancel]

theorem transport_open_infinity_pair
    (x : (pdInfinityRing X)) (y : (pdInfinityRing Y))
    (he : HEq ((traceCurveExtension X k).infinity x) ((traceCurveExtension Y k).infinity y)) :
    ∃ (P : MvPolynomial (Fin 2) O) (Q : MvPolynomial (Fin 2) S),
      map (algebraMap O k) P = map (algebraMap S k) Q ∧
      (eval₂Hom (algebraMap O (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X]) P = x ∧ (eval₂Hom (algebraMap S (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y]) Q = y := by
  obtain ⟨Q,hQ⟩ := transport_plane_infinity Y y
  obtain ⟨P,hP⟩ := MvPolynomial.map_surjective _ sur (map (algebraMap S k) Q)
  let a := (eval₂Hom (algebraMap O (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X])
  have eqv (A B : WeierstrassCurve.Affine k) (h : A = B) (T : MvPolynomial (Fin 2) k) :
      HEq ((eval₂Hom (algebraMap k (pdInfinityRing A)) ![traceFrobT A,traceFrobZ A]) T) ((eval₂Hom (algebraMap k (pdInfinityRing B)) ![traceFrobT B,traceFrobZ B]) T) := by subst B; rfl
  have hh : (traceCurveExtension X k).infinity (x - a P) = 0 := by
    rw [map_sub,sub_eq_zero]
    apply eq_of_heq
    refine he.trans ?_
    rw [← hQ]
    change HEq ((traceCurveExtension Y k).infinity (eval₂ _ _ Q))
      ((traceCurveExtension X k).infinity (eval₂ (algebraMap O (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X] P))
    rw [transport_plane_infinity_base,transport_plane_infinity_base,hP]
    exact eqv _ _ eq.symm _
  obtain ⟨T,hT,ht⟩ := transport_plane_infinity_kernel X k sur _ hh
  refine ⟨T+P,Q,by rw [map_add,ht,zero_add,hP],?_,hQ⟩
  change a (T+P) = x
  rw [map_add,show a T = x - a P from hT,sub_add_cancel]

end Q484.Crystal
