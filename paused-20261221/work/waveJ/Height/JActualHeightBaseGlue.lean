import JActualHeightBaseClosed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable (K : Type) [Field K] {n : ℕ}
theorem actualBaseGlue
    (compat : ∀ i j, pullback.fst
        (jointPivotOpen (pullback.fst (projection (Fin n) K) (projection (Fin n) K)) (pullback.snd (projection (Fin n) K) (projection (Fin n) K)) i).ι
        (jointPivotOpen (pullback.fst (projection (Fin n) K) (projection (Fin n) K)) (pullback.snd (projection (Fin n) K) (projection (Fin n) K)) j).ι ≫
          (actualLocalSegre K (projection (Fin n) K) (actualBaseClosed K) i ≫ (U K i).ι) =
      pullback.snd
        (jointPivotOpen (pullback.fst (projection (Fin n) K) (projection (Fin n) K)) (pullback.snd (projection (Fin n) K) (projection (Fin n) K)) i).ι
        (jointPivotOpen (pullback.fst (projection (Fin n) K) (projection (Fin n) K)) (pullback.snd (projection (Fin n) K) (projection (Fin n) K)) j).ι ≫
          (actualLocalSegre K (projection (Fin n) K) (actualBaseClosed K) j ≫ (U K j).ι)) :
    ∃ s : pullback (projection (Fin n) K) (projection (Fin n) K) ⟶ space (Fin n × Fin n) K, IsClosedImmersion s ∧
      ∀ i, (jointPivotOpen (pullback.fst (projection (Fin n) K) (projection (Fin n) K)) (pullback.snd (projection (Fin n) K) (projection (Fin n) K)) i).ι ≫ s =
        actualLocalSegre K (projection (Fin n) K) (actualBaseClosed K) i ≫ (U K i).ι := by
  exact actualClosedGlue K (projection (Fin n) K) (actualBaseClosed K) (actualRatioClosed K) (actualRatioClosed K) compat

end Q484.Projection.ProjectiveChart
