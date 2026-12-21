import Q484.Geometry.Milne

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {K : Type} [Field K] (A : AbelianVariety K)
    (L : Type) [Field L] [Algebra K L]

-- Q484/Geometry/Isogeny.lean, multiplication_surjective and
-- multiplication_surjective_over use these two projections of Over.w.
theorem tree_origin_section :
    (0 : A.points).toMul.left ≫ A.variety.hom = 𝟙 _ :=
  Over.w (0 : A.points).toMul

theorem tree_origin_over :
    (0 : A.pointsOver L).toMul.left ≫ A.variety.hom = fieldSpecMap K L :=
  Over.w (0 : A.pointsOver L).toMul

theorem tree_origin_base_change :
    (0 : A.pointsOver L).toMul.left =
      fieldSpecMap K L ≫ (0 : A.points).toMul.left := by
  let u : Over.mk (fieldSpecMap K L) ⟶ Over.mk (𝟙 _) :=
    Over.homMk (fieldSpecMap K L) (Category.comp_id _)
  have h : (0 : A.pointsOver L).toMul = u ≫ (0 : A.points).toMul := by
    change toUnit _ ≫ η[A.variety] = u ≫ toUnit _ ≫ η[A.variety]
    rw [← Category.assoc]
    exact congrArg (fun f => f ≫ η[A.variety]) (isTerminalTensorUnit.hom_ext _ _)
  exact congrArg (fun f => f.left) h

theorem tree_origin_two_kernel :
    (0 : A.pointsOver L).toMul.left ≫ (A.multiplication 2).left =
      fieldSpecMap K L ≫ (0 : A.points).toMul.left := by
  rw [← A.tree_origin_base_change L]
  have h : (0 : A.pointsOver L).toMul ≫ A.multiplication 2 =
      (0 : A.pointsOver L).toMul := by
    rw [A.multiplication_apply]
    simp
  exact congrArg (fun f => f.left) h

end Q484.Geometry.AbelianVariety
