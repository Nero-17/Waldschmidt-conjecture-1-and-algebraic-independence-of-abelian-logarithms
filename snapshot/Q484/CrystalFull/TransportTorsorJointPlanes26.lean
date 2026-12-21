import Q484.CrystalFull.TransportPlaneBase
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 2200000

theorem firstJointPlanes26 {O k κ : Type u}
    [CommRing O] [Field k] [Field κ] [Algebra O κ] [Algebra k κ]
    (X : WeierstrassCurve.Affine O) (Y : WeierstrassCurve.Affine k)
    (eq : X.map (algebraMap O κ) = Y.map (algebraMap k κ))
    (b : pdInfinityRing X) (e d : X.CoordinateRing)
    (B : pdInfinityRing Y) (E D : Y.CoordinateRing)
    (P Q R : MvPolynomial (Fin 2) O) (P₀ Q₀ R₀ : MvPolynomial (Fin 2) k)
    (hP : eval₂ (algebraMap O (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X] P = b)
    (hQ : eval₂ (algebraMap O X.CoordinateRing) ![traceFrobX X,traceFrobY X] Q = e)
    (hR : eval₂ (algebraMap O X.CoordinateRing) ![traceFrobX X,traceFrobY X] R = d)
    (hP₀ : eval₂ (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y] P₀ = B)
    (hQ₀ : eval₂ (algebraMap k Y.CoordinateRing) ![traceFrobX Y,traceFrobY Y] Q₀ = E)
    (hR₀ : eval₂ (algebraMap k Y.CoordinateRing) ![traceFrobX Y,traceFrobY Y] R₀ = D)
    (eqP : MvPolynomial.map (algebraMap O κ) P = MvPolynomial.map (algebraMap k κ) P₀)
    (eqQ : MvPolynomial.map (algebraMap O κ) Q = MvPolynomial.map (algebraMap k κ) Q₀)
    (eqR : MvPolynomial.map (algebraMap O κ) R = MvPolynomial.map (algebraMap k κ) R₀) :
    HEq ((traceCurveExtension X κ).infinity b) ((traceCurveExtension Y κ).infinity B) ∧
    HEq ((traceCurveExtension X κ).affine e) ((traceCurveExtension Y κ).affine E) ∧
    HEq ((traceCurveExtension X κ).affine d) ((traceCurveExtension Y κ).affine D) := by
  have infEq (A C : WeierstrassCurve.Affine κ) (h : A = C)
      (p q : MvPolynomial (Fin 2) κ) (hp : p = q) :
      HEq (eval₂ (algebraMap κ (pdInfinityRing A)) ![traceFrobT A,traceFrobZ A] p) (eval₂ (algebraMap κ (pdInfinityRing C)) ![traceFrobT C,traceFrobZ C] q) := by
    subst C
    subst q
    exact HEq.rfl
  have affEq (A C : WeierstrassCurve.Affine κ) (h : A = C)
      (p q : MvPolynomial (Fin 2) κ) (hp : p = q) :
      HEq (eval₂ (algebraMap κ A.CoordinateRing) ![traceFrobX A,traceFrobY A] p) (eval₂ (algebraMap κ C.CoordinateRing) ![traceFrobX C,traceFrobY C] q) := by
    subst C
    subst q
    exact HEq.rfl
  refine ⟨?_,?_,?_⟩
  · rw [← hP, ← hP₀, transport_plane_infinity_base, transport_plane_infinity_base]
    exact infEq _ _ eq _ _ eqP
  · rw [← hQ, ← hQ₀, transport_plane_affine_base, transport_plane_affine_base]
    exact affEq _ _ eq _ _ eqQ
  · rw [← hR, ← hR₀, transport_plane_affine_base, transport_plane_affine_base]
    exact affEq _ _ eq _ _ eqR
#print axioms firstJointPlanes26
end Q484.Crystal.NeroFirstCopy
