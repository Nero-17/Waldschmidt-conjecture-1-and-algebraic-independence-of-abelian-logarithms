import Q484.CrystalFull.TransportTorsorJointFour25
import Q484.CrystalFull.TransportTorsorJointPlanes26
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 4000000
theorem firstJointModel26 {O O₂ k κ : Type u} [CommRing O] [CommRing O₂] [Field k] [Field κ]
    [Algebra O κ] [Algebra O₂ κ] [Algebra k κ]
    (X : WeierstrassCurve.Affine O) (X₂ : WeierstrassCurve.Affine O₂)
    (Y : WeierstrassCurve.Affine k) (B : pdInfinityRing Y) (E D : Y.CoordinateRing)
    (b : pdInfinityRing X) (e d : X.CoordinateRing)
    (b₂ : pdInfinityRing X₂) (e₂ d₂ : X₂.CoordinateRing)
    (eq : X.map (algebraMap O κ) = Y.map (algebraMap k κ))
    (eq₂ : X₂.map (algebraMap O₂ κ) = Y.map (algebraMap k κ))
    (P Q R : MvPolynomial (Fin 2) O) (P₀ Q₀ R₀ : MvPolynomial (Fin 2) k)
    (hP : eval₂ (algebraMap O (pdInfinityRing X)) ![traceFrobT X,traceFrobZ X] P = b)
    (hQ : eval₂ (algebraMap O X.CoordinateRing) ![traceFrobX X,traceFrobY X] Q = e)
    (hR : eval₂ (algebraMap O X.CoordinateRing) ![traceFrobX X,traceFrobY X] R = d)
    (hP₀ : eval₂ (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y] P₀ = B)
    (hQ₀ : eval₂ (algebraMap k Y.CoordinateRing) ![traceFrobX Y,traceFrobY Y] Q₀ = E)
    (hR₀ : eval₂ (algebraMap k Y.CoordinateRing) ![traceFrobX Y,traceFrobY Y] R₀ = D)
    (eqP : MvPolynomial.map (algebraMap O κ) P = MvPolynomial.map (algebraMap k κ) P₀)
    (eqQ : MvPolynomial.map (algebraMap O κ) Q = MvPolynomial.map (algebraMap k κ) Q₀)
    (eqR : MvPolynomial.map (algebraMap O κ) R = MvPolynomial.map (algebraMap k κ) R₀)
    (joint : HEq ((traceCurveExtension X κ).infinity b) ((traceCurveExtension X₂ κ).infinity b₂) ∧
      HEq ((traceCurveExtension X κ).affine e) ((traceCurveExtension X₂ κ).affine e₂) ∧
      HEq ((traceCurveExtension X κ).affine d) ((traceCurveExtension X₂ κ).affine d₂)) :
    ∃ v : Fin 4 → MvPolynomial (Fin 2) k, firstFourEval25 Y B E D v ∧
      firstFourEval25 (X.map (algebraMap O κ)) ((traceCurveExtension X κ).infinity b)
        ((traceCurveExtension X κ).affine e) ((traceCurveExtension X κ).affine d)
        (fun i => map (algebraMap k κ) (v i)) ∧
      firstFourEval25 (X₂.map (algebraMap O₂ κ)) ((traceCurveExtension X₂ κ).infinity b₂)
        ((traceCurveExtension X₂ κ).affine e₂) ((traceCurveExtension X₂ κ).affine d₂)
        (fun i => map (algebraMap k κ) (v i)) := by
  obtain ⟨hb,he,hd⟩ := firstJointPlanes26 X Y eq b e d B E D P Q R P₀ Q₀ R₀
    hP hQ hR hP₀ hQ₀ hR₀ eqP eqQ eqR
  exact firstJointFour25 X X₂ Y B E D b e d b₂ e₂ d₂ eq eq₂ hb he hd joint
#print axioms firstJointModel26
end Q484.Crystal.NeroFirstCopy