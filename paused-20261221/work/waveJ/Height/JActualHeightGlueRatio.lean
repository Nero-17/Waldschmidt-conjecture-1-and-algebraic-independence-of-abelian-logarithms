import JActualHeightRatioClosed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable (K : Type) [Field K] {n : ℕ}
    (p : space (Fin n) K ⟶ Spec (.of K))
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)

theorem actualClosedGlueOfCompatibility
    (compat : ∀ i j, pullback.fst
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫
          (actualLocalSegre K p base i ≫ (U K i).ι) =
      pullback.snd
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫
          (actualLocalSegre K p base j ≫ (U K j).ι)) :
    ∃ s : pullback p p ⟶ space (Fin n × Fin n) K, IsClosedImmersion s ∧
      ∀ i, (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι ≫ s =
        actualLocalSegre K p base i ≫ (U K i).ι := by
  exact actualClosedGlue K p base (actualRatioClosed K) (actualRatioClosed K) compat

end Q484.Projection.ProjectiveChart
