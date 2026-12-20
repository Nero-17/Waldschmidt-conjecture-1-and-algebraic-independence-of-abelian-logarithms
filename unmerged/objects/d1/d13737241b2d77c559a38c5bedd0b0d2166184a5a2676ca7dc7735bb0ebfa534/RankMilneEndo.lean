import Q484.Rank.BaseReduced
import Q484.Geometry.ClosedDense
import Q484.Mixed.DenseExt

namespace Q484.HeightFull
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false in
private theorem milneDense {L : Type} [Field L] (K : Type) [Field K] [Algebra L K] [IsAlgClosed K]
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



private theorem milneSmooth {L : Type} [Field L] (X Y : Over (Spec (.of L))) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  let i : X ⊗ Y ≅ Limits.prod X Y := (CartesianMonoidalCategory.tensorProductIsBinaryProduct X Y).conePointUniqueUpToIso (Limits.limit.isLimit _)
  have e : (Limits.prod X Y).hom = (Over.prodLeftIsoPullback X Y).hom ≫
      Limits.pullback.fst X.hom Y.hom ≫ X.hom := by
    rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]
  rw [← Over.w i.hom, e]
  infer_instance




private theorem milneGroup {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {M : C} [GrpObj M] (f : M ⟶ M)
    (hm : μ[M] ≫ f = (f ⊗ₘ f) ≫ μ[M]) : IsMonHom f := by
  have h : ∀ {X : C} (x y : X ⟶ M), (x * y) ≫ f = (x ≫ f) * (y ≫ f) := by
    intro X x y
    rw [Hom.mul_def, Category.assoc, hm, lift_map_assoc, Hom.mul_def]
  refine ⟨?_, hm⟩
  have hh := h (1 : 𝟙_ C ⟶ M) 1
  rw [one_mul] at hh
  have ho : (1 : 𝟙_ C ⟶ M) ≫ f = 1 := by
    exact mul_left_cancel (hh.symm.trans (mul_one _).symm)
  simpa only [Hom.one_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp] using ho


theorem rankMilneEndo {L K : Type} [Field L] [Field K] [Algebra L K] [IsAlgClosed K]
    (A : AbelianVariety L) (d : A.pointsOver K →+ A.pointsOver K)
    (u : A.variety ⟶ A.variety) (hd : ∀ y, (d y).toMul = y.toMul ≫ u) : IsMonHom u := by
  have hs := milneSmooth A.variety A.variety
  have hr := Q484.Rank.reduced_smooth_scheme (A.variety ⊗ A.variety).hom
  apply milneGroup
  refine Q484.Mixed.denseExtOver _ _
    (fun x : Over.mk (fieldSpecMap L K) ⟶ A.variety ⊗ A.variety => x)
    (fun _ => (⊥ : PrimeSpectrum K)) (milneDense K _) ?_
  intro x
  have h (a b : A.pointsOver K) :
      (a.toMul * b.toMul) ≫ u = (a.toMul ≫ u) * (b.toMul ≫ u) := by
    change (a+b).toMul ≫ u = _
    rw [← hd (a+b), map_add, ← hd a, ← hd b]
    rfl
  have hh := h (Additive.ofMul (x ≫ fst _ _)) (Additive.ofMul (x ≫ snd _ _))
  change ((x ≫ fst _ _) * (x ≫ snd _ _)) ≫ u =
    ((x ≫ fst _ _) ≫ u) * ((x ≫ snd _ _) ≫ u) at hh
  rw [Hom.mul_def, Hom.mul_def, lift_comp_fst_snd, ← lift_map_assoc,
    lift_comp_fst_snd, Category.assoc] at hh
  exact hh

#print axioms rankMilneEndo
end Q484.HeightFull

