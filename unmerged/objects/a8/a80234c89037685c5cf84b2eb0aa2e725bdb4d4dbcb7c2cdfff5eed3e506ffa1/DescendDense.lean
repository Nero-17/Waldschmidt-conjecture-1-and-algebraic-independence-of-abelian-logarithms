import Q484.Geometry.Abelian
import Q484.Geometry.ClosedDense



namespace Q484.HeightFull
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
theorem descendDense {L : Type} [Field L] (K : Type) [Field K] [Algebra L K] [CharZero K] [IsAlgClosed K]
    (X : Over (Spec (.of L))) [LocallyOfFiniteType X.hom] :
    Dense (Set.range (fun x : Over.mk (fieldSpecMap L K) ⟶ X =>
      x.left (⊥ : PrimeSpectrum K))) := by
  let π := pullback.fst X.hom (fieldSpecMap L K)
  let B := Over.mk (pullback.snd X.hom (fieldSpecMap L K))
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd X.hom (fieldSpecMap L K))
    infer_instance
  have : Surjective (fieldSpecMap L K) := by
    constructor
    intro z
    exact ⟨(⊥ : PrimeSpectrum K), Subsingleton.elim (α := PrimeSpectrum L) _ _⟩
  have hπ : Function.Surjective π := (pullback.fst X.hom (fieldSpecMap L K)).surjective
  intro z
  obtain ⟨w, rfl⟩ := hπ z
  apply closure_mono _ (image_closure_subset_closure_image π.continuous
    (Set.mem_image_of_mem π (dense_closedPoints_over_field B w)))
  rintro _ ⟨y, hy, rfl⟩
  change IsClosed {y} at hy
  let q := pointOfClosedPoint (pullback.snd X.hom (fieldSpecMap L K)) y hy
  have hc : (q ≫ π) ≫ X.hom = fieldSpecMap L K := by
    unfold π q
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  refine ⟨Over.homMk (q ≫ π) hc, ?_⟩
  exact congrArg π (pointOfClosedPoint_apply (pullback.snd X.hom (fieldSpecMap L K)) y hy
    (⊥ : PrimeSpectrum K))



end Q484.HeightFull
