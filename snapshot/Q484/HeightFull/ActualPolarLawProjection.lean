import Q484.HeightFull.ActualPolarLawNeighborhood
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem actualPolarLawProjection {S R X T : Scheme.{0}} (σ : S ⟶ R)
    (V : S.Opens) (j : X ⟶ pullback σ σ)
    (F G : X ⟶ V.toScheme)
    (hF : F ≫ V.ι = j ≫ pullback.fst σ σ)
    (hG : G ≫ V.ι = j ≫ pullback.snd σ σ)
    (H : Γ(X,⊤)) (q : T ⟶ (X.basicOpen H).toScheme)
    (f g : T ⟶ V.toScheme)
    (hf : f ≫ V.ι = (q ≫ (X.basicOpen H).ι ≫ j) ≫ pullback.fst σ σ)
    (hg : g ≫ V.ι = (q ≫ (X.basicOpen H).ι ≫ j) ≫ pullback.snd σ σ)
    (L : (pullback σ σ).Opens) (a : L.toScheme ⟶ T)
    (ha : a ≫ q ≫ (X.basicOpen H).ι ≫ j = L.ι) :
    let m := q ≫ (X.basicOpen H).ι
    m ≫ F = f ∧ m ≫ G = g ∧
    (a ≫ f) ≫ V.ι = L.ι ≫ pullback.fst σ σ ∧
    (a ≫ g) ≫ V.ι = L.ι ≫ pullback.snd σ σ := by
  intro m
  refine ⟨(cancel_mono V.ι).mp ?_,(cancel_mono V.ι).mp ?_,?_,?_⟩
  · simp only [m,Category.assoc,hF,hf]
  · simp only [m,Category.assoc,hG,hg]
  · rw [Category.assoc,hf,← ha]
    simp only [Category.assoc]
  · rw [Category.assoc,hg,← ha]
    simp only [Category.assoc]

#print axioms actualPolarLawProjection
end Q484.HeightFull
