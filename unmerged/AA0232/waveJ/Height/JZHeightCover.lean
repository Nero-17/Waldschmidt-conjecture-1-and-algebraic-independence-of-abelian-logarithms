import JTHeightCover
import JPHeightGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {n : ℕ} {X : Scheme.{0}}
    (e d : X ⟶ space (Fin n) K)
    (f : ∀ p : Fin n × Fin n, (jointPivotOpen e d p).toScheme ⟶ (U K p).toScheme)

theorem jointPivotProjectiveGlue
    (hf : ∀ p q, pullback.fst (jointPivotOpen e d p).ι (jointPivotOpen e d q).ι ≫
        (f p ≫ (U K p).ι) =
      pullback.snd (jointPivotOpen e d p).ι (jointPivotOpen e d q).ι ≫
        (f q ≫ (U K q).ι)) :
    ∃! s : X ⟶ space (Fin n × Fin n) K,
      ∀ p, (jointPivotOpen e d p).ι ≫ s = f p ≫ (U K p).ι := by
  exact JPHeightGlue (jointPivotCover e d)
    (fun p => f p ≫ (U K p).ι) hf

theorem jointPivotProjectiveSwap
    (s : X ⟶ space (Fin n × Fin n) K)
    (hs : ∀ p, (jointPivotOpen e d p).ι ≫ s = f p ≫ (U K p).ι)
    (inv : X ⟶ X)
    (transpose : space (Fin n × Fin n) K ⟶ space (Fin n × Fin n) K)
    (swap : ∀ p, (jointPivotOpen e d p).toScheme ⟶
      (jointPivotOpen e d p.swap).toScheme)
    (hi : ∀ p, (jointPivotOpen e d p).ι ≫ inv =
      swap p ≫ (jointPivotOpen e d p.swap).ι)
    (ht : ∀ p, swap p ≫ f p.swap ≫ (U K p.swap).ι =
      f p ≫ (U K p).ι ≫ transpose) :
    inv ≫ s = s ≫ transpose := by
  apply jointPivotHomExt e d
  intro p
  rw [← Category.assoc, hi p, Category.assoc, hs p.swap,
    ← Category.assoc (jointPivotOpen e d p).ι s transpose, hs p, Category.assoc]
  exact ht p

end Q484.AddChange
