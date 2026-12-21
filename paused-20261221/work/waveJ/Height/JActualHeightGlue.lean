import JActualHeightOpen
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable (K : Type) [Field K] {n : ℕ}
    (p : space (Fin n) K ⟶ Spec (.of K))
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)

noncomputable def actualLocalSegre (i : Fin n × Fin n) :=
  (actualProductChart K p base i).hom ≫ chartSpec K i.1 i.2 ≫ (jaaAffineIso K i).inv

theorem actualClosedGlue
    (source : ∀ i j : Fin n, j ≠ i → actualChartOpen K i j)
    (target : ∀ i j : Fin n × Fin n, j ≠ i → actualChartOpen K i j)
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
  refine nativeClosedGlue K p (actualProductChart K p base)
    (actualLocalSegre K p base) (fun _ => rfl) compat ?_
  intro i j x hx
  by_cases h : j = i
  · subst j
    exact x.property
  have openSource : ∀ a b : Fin n, actualChartOpen K a b := by
    intro a b
    by_cases he : b = a
    · subst b
      exact actualChartOpen_self K a
    exact source a b he
  have ht : (actualProductChart K p base i).hom x ∈
      (chartSpec K i.1 i.2 ⁻¹ᵁ PrimeSpectrum.basicOpen
        (chartCoord K i.1 i.2 j.1 j.2)) := by
    exact (target i j h (chartSpec K i.1 i.2 ((actualProductChart K p base i).hom x))).mp hx
  rw [chartSpec_preimage_overlap] at ht
  exact ⟨(actualChartOpen_fst K p base i j.1 (openSource _ _) x).mpr ht.1,
    (actualChartOpen_snd K p base i j.2 (openSource _ _) x).mpr ht.2⟩

end Q484.Projection.ProjectiveChart
