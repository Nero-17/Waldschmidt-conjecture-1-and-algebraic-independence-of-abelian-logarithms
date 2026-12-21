import JActualHeightRatioClosed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem actualLocalSegreMembership (K : Type) [Field K] {n : ℕ}
    (p : space (Fin n) K ⟶ Spec (.of K))
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (i j : Fin n × Fin n)
    (x : (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).toScheme) :
    (actualLocalSegre K p base i ≫ (U K i).ι) x ∈ U K j ↔
      x.1 ∈ jointPivotOpen (pullback.fst p p) (pullback.snd p p) j := by
  by_cases h : j = i
  · subst j
    exact iff_of_true ((actualLocalSegre K p base i) x).2 x.2
  have src : ∀ a b : Fin n, actualChartOpen K a b := by
    intro a b
    by_cases e : b = a
    · subst b
      exact actualChartOpen_self K a
    exact actualRatioClosed K a b e
  have ht := actualRatioClosed K i j h
    (chartSpec K i.1 i.2 ((actualProductChart K p base i).hom x))
  refine ht.trans ?_
  change (actualProductChart K p base i).hom x ∈
    (chartSpec K i.1 i.2 ⁻¹ᵁ PrimeSpectrum.basicOpen (chartCoord K i.1 i.2 j.1 j.2)) ↔ _
  rw [chartSpec_preimage_overlap]
  exact and_congr (actualChartOpen_fst K p base i j.1 (src _ _) x).symm
    (actualChartOpen_snd K p base i j.2 (src _ _) x).symm
end Q484.Projection.ProjectiveChart
