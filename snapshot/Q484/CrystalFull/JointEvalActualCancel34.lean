import Q484.CrystalFull.JointEvalCancel33

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull MvPolynomial
universe u
set_option maxHeartbeats 3500000

theorem firstJointEvalActualCancel34 {O O₂ κ : Type u} {A : Type*} [CommRing O] [CommRing O₂]
    [Field κ] [Algebra O κ] [Algebra O₂ κ] [CommRing A]
    (W : WeierstrassCurve.Affine O) (W₂ : WeierstrassCurve.Affine O₂)
    (k : Subfield κ) (Y : WeierstrassCurve.Affine k)
    (h₁ : W.map (algebraMap O κ) = Y.map (algebraMap k κ))
    (h₂ : W₂.map (algebraMap O₂ κ) = Y.map (algebraMap k κ))
    (b : pdInfinityRing W) (e d : W.CoordinateRing)
    (b₂ : pdInfinityRing W₂) (e₂ d₂ : W₂.CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) k)
    (h : firstFourEval25 (W.map (algebraMap O κ)) ((traceCurveExtension W κ).infinity b)
      ((traceCurveExtension W κ).affine e) ((traceCurveExtension W κ).affine d)
      (fun i => map (algebraMap k κ) (v i)))
    (h' : firstFourEval25 (W₂.map (algebraMap O₂ κ)) ((traceCurveExtension W₂ κ).infinity b₂)
      ((traceCurveExtension W₂ κ).affine e₂) ((traceCurveExtension W₂ κ).affine d₂)
      (fun i => map (algebraMap k κ) (v i)))
    (f : (Y.map (algebraMap k κ)).CoordinateRing →+* A)
    (s : pdInfinityRing (Y.map (algebraMap k κ)) →+* A) :
    s (h₁ ▸ (traceCurveExtension W κ).infinity b : pdInfinityRing (Y.map (algebraMap k κ))) =
      s (h₂ ▸ (traceCurveExtension W₂ κ).infinity b₂ : pdInfinityRing (Y.map (algebraMap k κ))) ∧
    f (h₁ ▸ (traceCurveExtension W κ).affine d : (Y.map (algebraMap k κ)).CoordinateRing) =
      f (h₂ ▸ (traceCurveExtension W₂ κ).affine d₂ : (Y.map (algebraMap k κ)).CoordinateRing) ∧
    f (h₁ ▸ (traceCurveExtension W κ).affine e : (Y.map (algebraMap k κ)).CoordinateRing) =
      f (h₂ ▸ (traceCurveExtension W₂ κ).affine e₂ : (Y.map (algebraMap k κ)).CoordinateRing) := by
  obtain ⟨hb,he,hd⟩ := firstJointEvalRead33 _ _ _ h₁ h₂
    ((traceCurveExtension W κ).infinity b) ((traceCurveExtension W κ).affine e)
    ((traceCurveExtension W κ).affine d) ((traceCurveExtension W₂ κ).infinity b₂)
    ((traceCurveExtension W₂ κ).affine e₂) ((traceCurveExtension W₂ κ).affine d₂)
    (fun i => map (algebraMap k κ) (v i)) h h' f s
  exact ⟨hb, hd, he⟩

#print axioms firstJointEvalActualCancel34
end Q484.Crystal.NeroFirstCopy
