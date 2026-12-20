import Q484.CrystalFull.TransportTorsorJointChoose26
import Q484.Crystal.ExceptionNeroFirstResidueSelection
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 5000000
theorem firstJointFinite26 {O O₂ F κ : Type u} [CommRing O] [CommRing O₂] [Field F] [Field κ]
    [Algebra O κ] [Algebra O₂ κ] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F]
    (ρ : O →+* F) (sur : Function.Surjective ρ) (j : F →+* κ)
    (hρ : algebraMap O κ = j.comp ρ) (s : Finset O) (ζ : F)
    (X : WeierstrassCurve.Affine O) (X₂ : WeierstrassCurve.Affine O₂)
    (b : pdInfinityRing X) (e d : X.CoordinateRing)
    (b₂ : pdInfinityRing X₂) (e₂ d₂ : X₂.CoordinateRing)
    (joint : HEq ((traceCurveExtension X κ).infinity b) ((traceCurveExtension X₂ κ).infinity b₂) ∧
      HEq ((traceCurveExtension X κ).affine e) ((traceCurveExtension X₂ κ).affine e₂) ∧
      HEq ((traceCurveExtension X κ).affine d) ((traceCurveExtension X₂ κ).affine d₂)) :
    ∃ k : Subfield κ, Finite k ∧ Function.Surjective (transportPreimageMap (j.comp ρ) k) ∧
      (∀ x ∈ s, x ∈ transportPreimage (j.comp ρ) k) ∧ j ζ ∈ k ∧
      ∀ (Y : WeierstrassCurve.Affine k),
      X.map (algebraMap O κ) = Y.map (algebraMap k κ) →
      X₂.map (algebraMap O₂ κ) = Y.map (algebraMap k κ) →
    ∃ (B : pdInfinityRing Y) (E D : Y.CoordinateRing),
    ∃ v : Fin 4 → MvPolynomial (Fin 2) k, firstFourEval25 Y B E D v ∧
      firstFourEval25 (X.map (algebraMap O κ)) ((traceCurveExtension X κ).infinity b)
        ((traceCurveExtension X κ).affine e) ((traceCurveExtension X κ).affine d)
        (fun i => map (algebraMap k κ) (v i)) ∧
      firstFourEval25 (X₂.map (algebraMap O₂ κ)) ((traceCurveExtension X₂ κ).infinity b₂)
        ((traceCurveExtension X₂ κ).affine e₂) ((traceCurveExtension X₂ κ).affine d₂)
        (fun i => map (algebraMap k κ) (v i)) := by
  obtain ⟨P,hP⟩ := transport_plane_infinity X b
  obtain ⟨Q,hQ⟩ := transport_plane_affine X e
  obtain ⟨R,hR⟩ := transport_plane_affine X d
  let V : Fin 3 → MvPolynomial (Fin 2) O := ![P,Q,R]
  obtain ⟨k,fin,onto,hs,hζ,T,ht⟩ := firstResidueSelection (p:=p) ρ sur j s ζ
    (fun i : Fin 3 => MvPolynomial.map ρ (V i))
  refine ⟨k,fin,onto,hs,hζ,?_⟩
  intro Y eq eq₂
  have h (i : Fin 3) : MvPolynomial.map (algebraMap O κ) (V i) =
      MvPolynomial.map (algebraMap k κ) (T i) := by
    rw [hρ,← MvPolynomial.map_map]
    exact ht i
  exact firstJointChoose26 X X₂ Y b e d b₂ e₂ d₂ eq eq₂ P Q R hP hQ hR
    ⟨T 0,T 1,T 2,h 0,h 1,h 2⟩ joint
#print axioms firstJointFinite26
end Q484.Crystal.NeroFirstCopy
