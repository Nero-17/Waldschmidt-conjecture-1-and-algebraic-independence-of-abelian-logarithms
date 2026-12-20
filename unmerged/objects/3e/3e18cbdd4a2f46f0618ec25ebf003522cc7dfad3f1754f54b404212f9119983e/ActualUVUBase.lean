import Q484.HeightFull.ActualUVUOpen
import Q484.HeightFull.ActualVectorAtlasProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {S R : Scheme.{0}} {U V : S.Opens} {σ : S ⟶ R} {B : (pullback σ σ).Opens}

theorem baseUVU (p : B.toScheme ⟶ U.toScheme) (q : B.toScheme ⟶ V.toScheme)
    (hp : p ≫ U.ι = B.ι ≫ pullback.fst σ σ)
    (hq : q ≫ V.ι = B.ι ≫ pullback.snd σ σ)
    (A b s w x y : Γ(B.toScheme,⊤))
    (hw : w*(1-A*s*w-b*w^2)=s^3)
    (hu : IsUnit (1-A*s*w-b*w^2-x*s^2)) :
    ∃ c : Correction U V (𝟙 S) (pullback.fst σ σ) (pullback.snd σ σ) B, c.first = .inl p ∧ c.secondInput = .inr q ∧
      (∃ t, c.value=s*t) ∧ ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (X Y : ℂ),
      φ s=X*φ w → Y*φ w= -1 → X ≠ φ x →
      -((φ y-Y)/(φ x-X))-1/φ s=φ c.value := by
  obtain ⟨z,hz,h⟩ := actualUVU A b s w x y hw hu
  refine ⟨⟨.inl p,.inr q,?_,?_,z⟩,rfl,rfl,hz,?_⟩
  · rw [Category.comp_id]; exact hp
  · rw [Category.comp_id]; exact hq
  · intro φ X Y a d e
    exact (h φ X Y a d e).2
#print axioms baseUVU

theorem baseVUU (p : B.toScheme ⟶ V.toScheme) (q : B.toScheme ⟶ U.toScheme)
    (hp : p ≫ V.ι = B.ι ≫ pullback.fst σ σ)
    (hq : q ≫ U.ι = B.ι ≫ pullback.snd σ σ)
    (A b s w x y : Γ(B.toScheme,⊤))
    (hw : w*(1-A*s*w-b*w^2)=s^3)
    (hu : IsUnit (1-A*s*w-b*w^2-x*s^2)) :
    ∃ c : Correction U V (𝟙 S) (pullback.fst σ σ) (pullback.snd σ σ) B, c.first = .inr p ∧ c.secondInput = .inl q ∧
      (∃ t, c.value=s*t) ∧ ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (X Y : ℂ),
      φ s=X*φ w → Y*φ w= -1 → X ≠ φ x →
      -((Y-φ y)/(X-φ x))-1/φ s=φ c.value := by
  obtain ⟨z,hz,h⟩ := actualUVU A b s w x y hw hu
  refine ⟨⟨.inr p,.inl q,?_,?_,z⟩,rfl,rfl,hz,?_⟩
  · rw [Category.comp_id]; exact hp
  · rw [Category.comp_id]; exact hq
  · intro φ X Y a d e
    exact (h φ X Y a d e).1
#print axioms baseVUU
end
end Q484.HeightFull.ActualVectorAtlas
