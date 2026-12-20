import Q484.CrystalFull.TransportPlaneBase
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency true
variable {O k K : Type u} [CommRing O] [Field k] [Field K] [Algebra O k] [Algebra k K]

private theorem firstReadPoly {A B : Type u} [CommRing A] [CommRing B]
    [Algebra O A] [Algebra k B] (r : A →+* K) (s : B →ₐ[k] K)
    (hc : ∀ a, r (algebraMap O A a) = algebraMap k K (algebraMap O k a))
    (x y : A) (X Y : B) (hx : r x = s X) (hy : r y = s Y)
    (P : MvPolynomial (Fin 2) O) :
    r (eval₂Hom (algebraMap O A) ![x,y] P) =
      s (eval₂Hom (algebraMap k B) ![X,Y] (MvPolynomial.map (algebraMap O k) P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hc]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp]
    fin_cases i <;> simp [hx,hy]

theorem firstReadAffine (A : WeierstrassCurve.Affine O) (Y : WeierstrassCurve.Affine k)
    (eq : A.map (algebraMap O k) = Y)
    (r : A.CoordinateRing →+* K) (s : Y.CoordinateRing →ₐ[k] K)
    (hc : ∀ a, r (algebraMap O A.CoordinateRing a) = algebraMap k K (algebraMap O k a))
    (hx : r (traceFrobX A) = s (traceFrobX Y)) (hy : r (traceFrobY A) = s (traceFrobY Y))
    (x : A.CoordinateRing) :
    ∃ t : Y.CoordinateRing, HEq ((traceCurveExtension A k).affine x) t ∧ s t = r x := by
  subst Y
  obtain ⟨P,hP⟩ := transport_plane_affine A x
  refine ⟨(traceCurveExtension A k).affine x,HEq.rfl,?_⟩
  rw [← hP]
  change s ((traceCurveExtension A k).affine (eval₂ _ _ P)) = _
  rw [transport_plane_affine_base]
  exact (firstReadPoly r s hc _ _ _ _ hx hy P).symm

theorem firstReadInfinity (A : WeierstrassCurve.Affine O) (Y : WeierstrassCurve.Affine k)
    (eq : A.map (algebraMap O k) = Y)
    (r : pdInfinityRing A →+* K) (s : pdInfinityRing Y →ₐ[k] K)
    (hc : ∀ a, r (algebraMap O (pdInfinityRing A) a) = algebraMap k K (algebraMap O k a))
    (hx : r (traceFrobT A) = s (traceFrobT Y)) (hy : r (traceFrobZ A) = s (traceFrobZ Y))
    (x : pdInfinityRing A) :
    ∃ t : pdInfinityRing Y, HEq ((traceCurveExtension A k).infinity x) t ∧ s t = r x := by
  subst Y
  obtain ⟨P,hP⟩ := transport_plane_infinity A x
  refine ⟨(traceCurveExtension A k).infinity x,HEq.rfl,?_⟩
  rw [← hP]
  change s ((traceCurveExtension A k).infinity (eval₂ _ _ P)) = _
  rw [transport_plane_infinity_base]
  exact (firstReadPoly r s hc _ _ _ _ hx hy P).symm

#print axioms firstReadAffine
#print axioms firstReadInfinity
end Q484.Crystal.NeroFirstCopy
