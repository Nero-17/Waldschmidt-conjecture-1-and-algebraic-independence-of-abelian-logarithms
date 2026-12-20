import Q484.CrystalFull.TransportOpenRepresent
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 1800000
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]

theorem firstFourSame {ι : Type*} (sur : Function.Surjective (algebraMap O k))
    (A : ι → WeierstrassCurve.Affine O)
    (b : ∀ a, pdInfinityRing (A a)) (e d : ∀ a, (A a).CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) k)
    (hv : ∀ a,
      let W := (A a).map (algebraMap O k)
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (v 0) = traceFrobZ W ∧
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (v 1) =
        (traceCurveExtension (A a) k).infinity (b a) ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] (v 2) =
        traceFrobY W * (traceCurveExtension (A a) k).affine (e a) ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] (v 3) =
        (traceCurveExtension (A a) k).affine (d a)) :
    ∃ U : ι → Fin 4 → MvPolynomial (Fin 2) O,
      (∀ a i, MvPolynomial.map (algebraMap O k) (U a i) = v i) ∧
      ∀ a (R : Type u) [CommRing R] [Algebra O R],
      let W := (A a).map (algebraMap O R)
      eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
        (MvPolynomial.map (algebraMap O R) (U a 0)) = traceFrobZ W ∧
      eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
        (MvPolynomial.map (algebraMap O R) (U a 1)) = (traceCurveExtension (A a) R).infinity (b a) ∧
      eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
        (MvPolynomial.map (algebraMap O R) (U a 2)) =
          traceFrobY W * (traceCurveExtension (A a) R).affine (e a) ∧
      eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
        (MvPolynomial.map (algebraMap O R) (U a 3)) = (traceCurveExtension (A a) R).affine (d a) := by
  have inf (a : ι) (x : pdInfinityRing (A a)) (i : Fin 4)
      (h : let W := (A a).map (algebraMap O k)
           eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (v i) =
            (traceCurveExtension (A a) k).infinity x) :
      ∃ P : MvPolynomial (Fin 2) O, MvPolynomial.map (algebraMap O k) P = v i ∧
        eval₂ (algebraMap O (pdInfinityRing (A a))) ![traceFrobT (A a),traceFrobZ (A a)] P = x := by
    obtain ⟨P,hP⟩ := MvPolynomial.map_surjective _ sur (v i)
    let t := eval₂Hom (algebraMap O (pdInfinityRing (A a))) ![traceFrobT (A a),traceFrobZ (A a)]
    have hz : (traceCurveExtension (A a) k).infinity (x - t P) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact h.symm.trans ((congrArg _ hP.symm).trans (transport_plane_infinity_base k (A a) P).symm)
    obtain ⟨Q,hQ,hq⟩ := transport_plane_infinity_kernel (A a) k sur _ hz
    refine ⟨Q+P,by rw [map_add,hq,zero_add,hP],?_⟩
    change t (Q+P) = x
    rw [map_add,show t Q = x - t P from hQ,sub_add_cancel]
  have aff (a : ι) (x : (A a).CoordinateRing) (i : Fin 4)
      (h : let W := (A a).map (algebraMap O k)
           eval₂ (algebraMap k (W.CoordinateRing)) ![traceFrobX W,traceFrobY W] (v i) =
            (traceCurveExtension (A a) k).affine x) :
      ∃ P : MvPolynomial (Fin 2) O, MvPolynomial.map (algebraMap O k) P = v i ∧
        eval₂ (algebraMap O ((A a).CoordinateRing)) ![traceFrobX (A a),traceFrobY (A a)] P = x := by
    obtain ⟨P,hP⟩ := MvPolynomial.map_surjective _ sur (v i)
    let t := eval₂Hom (algebraMap O ((A a).CoordinateRing)) ![traceFrobX (A a),traceFrobY (A a)]
    have hz : (traceCurveExtension (A a) k).affine (x - t P) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact h.symm.trans ((congrArg _ hP.symm).trans (transport_plane_affine_base k (A a) P).symm)
    obtain ⟨Q,hQ,hq⟩ := transport_plane_affine_kernel (A a) k sur _ hz
    refine ⟨Q+P,by rw [map_add,hq,zero_add,hP],?_⟩
    change t (Q+P) = x
    rw [map_add,show t Q = x - t P from hQ,sub_add_cancel]

  choose P hP p using fun a => inf a (traceFrobZ (A a)) 0 ((hv a).1.trans (traceCurveExtension (A a) k).z.symm)
  choose Q hQ q using fun a => inf a (b a) 1 (hv a).2.1
  choose T hT t using fun a => aff a (traceFrobY (A a) * e a) 2 (by
    rw [map_mul,(traceCurveExtension (A a) k).y]
    exact (hv a).2.2.1)
  choose L hL l using fun a => aff a (d a) 3 (hv a).2.2.2
  refine ⟨fun a => ![P a,Q a,T a,L a],?_,?_⟩
  · intro a i
    fin_cases i
    · exact hP a
    · exact hQ a
    · exact hT a
    · exact hL a
  intro a R _ _ W
  refine ⟨?_,?_,?_,?_⟩
  · exact (transport_plane_infinity_base R (A a) (P a)).symm.trans
      ((congrArg (traceCurveExtension (A a) R).infinity (p a)).trans (traceCurveExtension (A a) R).z)
  · exact (transport_plane_infinity_base R (A a) (Q a)).symm.trans
      (congrArg (traceCurveExtension (A a) R).infinity (q a))
  · refine (transport_plane_affine_base R (A a) (T a)).symm.trans
      ((congrArg (traceCurveExtension (A a) R).affine (t a)).trans ?_)
    rw [map_mul,(traceCurveExtension (A a) R).y]
  · exact (transport_plane_affine_base R (A a) (L a)).symm.trans
      (congrArg (traceCurveExtension (A a) R).affine (l a))
#print axioms firstFourSame
end Q484.Crystal.NeroFirstCopy
