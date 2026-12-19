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
  intro W h
  simp only [MvPolynomial.map_map]
  exact h
#print axioms transport_torsor_eval24

theorem transport_torsor_common24 {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    {ι : Type*} (A : ι → WeierstrassCurve.Affine O)
    (b : ∀ a, pdInfinityRing (A a)) (e d : ∀ a, (A a).CoordinateRing)
    (E : WeierstrassCurve.Affine k) (B : pdInfinityRing E) (C D : E.CoordinateRing)
    (eq : ∀ a, (A a).map (algebraMap O k) = E)
    (hb : ∀ a, HEq ((traceCurveExtension (A a) k).infinity (b a)) B)
    (he : ∀ a, HEq ((traceCurveExtension (A a) k).affine (e a)) C)
    (hd : ∀ a, HEq ((traceCurveExtension (A a) k).affine (d a)) D) :
    ∃ v : Fin 4 → MvPolynomial (Fin 2) k, ∀ a,
      let W := (A a).map (algebraMap O k)
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (v 0) = traceFrobZ W ∧
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (v 1) =
        (traceCurveExtension (A a) k).infinity (b a) ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] (v 2) =
        traceFrobY W * (traceCurveExtension (A a) k).affine (e a) ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] (v 3) =
        (traceCurveExtension (A a) k).affine (d a) := by
  obtain ⟨P,hP⟩ := transport_plane_infinity E (traceFrobZ E)
  obtain ⟨Q,hQ⟩ := transport_plane_infinity E B
  obtain ⟨T,hT⟩ := transport_plane_affine E (traceFrobY E * C)
  obtain ⟨L,hL⟩ := transport_plane_affine E D
  have aux (W : WeierstrassCurve.Affine k) (x : pdInfinityRing W) (y z : W.CoordinateRing)
      (hw : W = E) (hx : HEq x B) (hy : HEq y C) (hz : HEq z D) :
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] P = traceFrobZ W ∧
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] Q = x ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] T = traceFrobY W * y ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] L = z := by
    subst W
    rw [eq_of_heq hx,eq_of_heq hy,eq_of_heq hz]
    exact ⟨hP,hQ,hT,hL⟩
  refine ⟨![P,Q,T,L],?_⟩
  intro a W
  exact aux W _ _ _ (eq a) (hb a) (he a) (hd a)
#print axioms transport_torsor_common24
end Q484.Crystal
