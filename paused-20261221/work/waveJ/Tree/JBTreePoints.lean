import JXTreeTransport

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {k : Type} [Field k] (B : AbelianVariety k)

theorem tree_field_spec_self (k : Type) [Field k] :
    fieldSpecMap k k = 𝟙 _ := by
  change Spec.map (𝟙 (CommRingCat.of k)) = 𝟙 _
  simp

-- Geometry/Points.lean: schemePoints, fieldSpecMap.
-- Geometry/Abelian.lean: points and pointsOver.
noncomputable def tree_points_self : B.pointsOver k ≃+ B.points := by
  have transport (T U : Over (Spec (.of k))) (h : T = U) :
      schemePoints B.variety T ≃+ schemePoints B.variety U := by
    cases h
    exact AddEquiv.refl _
  exact transport (Over.mk (fieldSpecMap k k)) (Over.mk (𝟙 _))
    (congrArg (fun f => Over.mk f) (tree_field_spec_self k))

noncomputable def tree_points_self_kernel :
    {x : B.pointsOver k // (2 : ℕ) • x = 0} ≃
      {y : B.points // (2 : ℕ) • y = 0} :=
  B.tree_two_kernel_transport B.tree_points_self

theorem tree_points_self_two_iff :
    (∃ x : B.pointsOver k, x ≠ 0 ∧ (2 : ℕ) • x = 0) ↔
      ∃ y : B.points, y ≠ 0 ∧ (2 : ℕ) • y = 0 :=
  B.tree_two_kernel_exists_iff B.tree_points_self

end Q484.Geometry.AbelianVariety
