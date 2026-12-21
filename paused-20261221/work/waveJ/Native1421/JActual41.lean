import FiniteRankActual
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ}

open Q484.Main Q484.Spectral Q484.Tensor Q484.OneEquation

theorem actual41CommonFamily (refs : ClassicalReferences)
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
      (∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        LinearIndependent T (N ∘ g) ∧
        Submodule.span T (N '' Set.range g) = Submodule.span T (N '' (Γ : Set A.points)) ∧
        logPreimage Γ L K = logPreimage Γ N T ∧
        ∀ v : Fin n → k, v ∈ V ↔ algebraMap k T ∘ v ∈ Submodule.span T (N '' (Γ : Set A.points))) := by
  obtain ⟨r,g,F,hg,hi,hs,V,desc,places,_⟩ :=
    finiteRankActual refs extension comparison boundary plane A chart good Γ p hd L hn complement milne
  exact ⟨r,g,F,hg,hi,hs,V,desc,places⟩

end Q484.Curve
