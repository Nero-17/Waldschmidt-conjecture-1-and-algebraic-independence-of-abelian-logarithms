import Q484.Main.Introduction25
import Q484.Curve.CommonNormalized

namespace Q484.Curve
open Q484.Geometry Q484.Main Q484.Spectral Q484.Tensor Q484.OneEquation
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem rankIntroductionCommon25 {k E : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [NontriviallyNormedField E] [CharZero E] [CompleteSpace E]
    [IsAlgClosed E] [Algebra k E] {A : AbelianVariety k} {n : ℕ}
    (refs : ClassicalReferences) (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E]
    (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → E)) (hL : A.normalizedLog p D L) :
    ∃ (r : ℕ) (g : Fin r → A.points), Set.range g ⊆ Γ ∧ LinearIndependent E (L ∘ g) ∧
      Submodule.span E (L '' Set.range g) = Submodule.span E (L '' (Γ : Set A.points)) ∧
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q D N →
        LinearIndependent T (N ∘ g) ∧
        Submodule.span T (N '' Set.range g) = Submodule.span T (N '' (Γ : Set A.points)) ∧
        logPreimage Γ L E = logPreimage Γ N T ∧
        ∀ v : Fin n → k, algebraMap k E ∘ v ∈ Submodule.span E (L '' (Γ : Set A.points)) ↔
          algebraMap k T ∘ v ∈ Submodule.span T (N '' (Γ : Set A.points)) := by
  exact common_tuple_normalized (introduction25 refs extension comparison boundary plane).2.1
    D hg Γ p hd L hL

#print axioms rankIntroductionCommon25
end Q484.Curve
