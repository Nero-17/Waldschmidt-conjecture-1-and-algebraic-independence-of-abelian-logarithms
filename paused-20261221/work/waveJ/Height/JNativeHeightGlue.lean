import JABHeightPreimage
import JZHeightCover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable (K : Type) [Field K] {n : ℕ}
    {S : Scheme.{0}} (p : space (Fin n) K ⟶ S)

theorem nativeClosedGlue
    (e : ∀ ij : Fin n × Fin n,
      (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).toScheme ≅
        Spec (.of (MvPolynomial
          ({u : Fin n // u ≠ ij.1} ⊕ {v : Fin n // v ≠ ij.2}) K)))
    (f : ∀ ij : Fin n × Fin n,
      (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).toScheme ⟶ (U K ij).toScheme)
    (coord : ∀ ij, f ij = (e ij).hom ≫ chartSpec K ij.1 ij.2 ≫
      Spec.map (CommRingCat.ofHom (jyChartEquiv K ij).symm.toRingHom) ≫
      (standardChartIso K ij).inv)
    (compat : ∀ i j, pullback.fst
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫ (f i ≫ (U K i).ι) =
      pullback.snd
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫ (f j ≫ (U K j).ι))
    (support : ∀ i j (x : ↥(jointPivotOpen (pullback.fst p p) (pullback.snd p p) i)),
      (f i ≫ (U K i).ι) x ∈ U K j →
      x.val ∈ jointPivotOpen (pullback.fst p p) (pullback.snd p p) j) :
    ∃ s : pullback p p ⟶ space (Fin n × Fin n) K, IsClosedImmersion s ∧
      ∀ i, (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι ≫ s =
        f i ≫ (U K i).ι := by
  obtain ⟨s, hs, _⟩ := jointPivotProjectiveGlue _ _ f compat
  refine ⟨s, jabSegreFromPreimage K p e s ?_ ?_, hs⟩
  · intro j
    apply le_antisymm
    · intro x hx
      have ht : x ∈ ⨆ i, jointPivotOpen (pullback.fst p p) (pullback.snd p p) i := by
        rw [jointPivotTop]
        exact Set.mem_univ _
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ht
      apply support i j ⟨x, hi⟩
      rw [← hs i]
      exact hx
    · intro x hx
      change ((jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫ s)
        ⟨x, hx⟩ ∈ U K j
      rw [hs j]
      exact (f j ⟨x, hx⟩).property
  · intro i
    rw [hs i, coord i]
    simp only [Category.assoc]
end Q484.Projection.ProjectiveChart
