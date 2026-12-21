import JActual41
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ}

open Q484.Main Q484.Spectral Q484.Tensor Q484.OneEquation

theorem secondActual41CommonFamily (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (A : AbelianVariety k) (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (complement : ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety k) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (milne : ∀ B Y : AbelianVariety k, Module.Finite ℤ (sectionTwelveOneHom B Y)) :
    ∃ (r : ℕ) (g : Fin r → A.points) (F : FamilyGeometry A g),
      Set.range g ⊆ Γ ∧ LinearIndependent K (L ∘ g) ∧
      Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A.points)) ∧
      ∃ V : Submodule k (Fin n → k),
      (∀ v, v ∈ V ↔ ∀ y : Fin F.d → k, finrank k (columnsAt (stollMatrix chart F) y) = r →
        v ∈ columnsAt (stollMatrix chart F) y) ∧
      ∀ (q₁ : ℕ) [Fact q₁.Prime] (T₁ : Type) [NontriviallyNormedField T₁] [CharZero T₁]
        [CompleteSpace T₁] [IsAlgClosed T₁] [Algebra k T₁] [NormedAlgebra ℚ_[q₁] T₁],
        Dense {z : T₁ | IsAlgebraic ℚ_[q₁] z} →
        ∀ N₁ : A.points →+ (Fin n → T₁), A.normalizedLog q₁ chart N₁ →
      ∀ (q₂ : ℕ) [Fact q₂.Prime] (T₂ : Type) [NontriviallyNormedField T₂] [CharZero T₂]
        [CompleteSpace T₂] [IsAlgClosed T₂] [Algebra k T₂] [NormedAlgebra ℚ_[q₂] T₂],
        Dense {z : T₂ | IsAlgebraic ℚ_[q₂] z} →
        ∀ N₂ : A.points →+ (Fin n → T₂), A.normalizedLog q₂ chart N₂ →
        LinearIndependent T₁ (N₁ ∘ g) ∧ LinearIndependent T₂ (N₂ ∘ g) ∧
        logPreimage Γ N₁ T₁ = logPreimage Γ N₂ T₂ ∧
        ∀ v : Fin n → k, algebraMap k T₁ ∘ v ∈ Submodule.span T₁ (N₁ '' Set.range g) ↔
          algebraMap k T₂ ∘ v ∈ Submodule.span T₂ (N₂ '' Set.range g) := by
  obtain ⟨r,g,F,hg,hi,hs,V,desc,places⟩ :=
    actual41CommonFamily refs extension comparison boundary plane A chart good Γ p hd L hn complement milne
  refine ⟨r,g,F,hg,hi,hs,V,desc,?_⟩
  intro q₁ _ T₁ _ _ _ _ _ _ hd₁ N₁ hn₁ q₂ _ T₂ _ _ _ _ _ _ hd₂ N₂ hn₂
  obtain ⟨hi₁,hs₁,hp₁,hv₁⟩ := places q₁ T₁ hd₁ N₁ hn₁
  obtain ⟨hi₂,hs₂,hp₂,hv₂⟩ := places q₂ T₂ hd₂ N₂ hn₂
  refine ⟨hi₁,hi₂,hp₁.symm.trans hp₂,?_⟩
  intro v
  rw [hs₁,hs₂]
  exact (hv₁ v).symm.trans (hv₂ v)

end Q484.Curve
