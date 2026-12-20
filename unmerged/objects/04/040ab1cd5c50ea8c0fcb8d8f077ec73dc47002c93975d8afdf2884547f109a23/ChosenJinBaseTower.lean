import Q484.HeightFull.RankStopSectionMarks
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Height
open Q484.Geometry Q484.Division Q484.HeightFull WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

theorem chosenJinBaseTower {I K F L : Type}
    [Field K] [DecidableEq K] [Field F] [DecidableEq F] [Algebra K F]
    [Field L] [DecidableEq L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    (W : WeierstrassCurve.Affine K)
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (π : I → (G ⟶ B)) [∀ i, IsMonHom (π i)]
    (P : I → W.Point)
    (φ : schemePoints B (Over.mk (fieldSpecMap K F)) → Point (W.baseChange F))
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) → Point (W.baseChange L))
    (cast : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ y) =
      b (towerPoints K F L B y))
    (proj : ∀ i, b (mapFieldPoints (π i) (restrictPoints G (fieldPointArrow K L) R)) =
      weierstrassBasePoint W L (P i)) :
    ∀ i, φ (mapFieldPoints (π i) (restrictPoints G (fieldPointArrow K F) R)) =
      weierstrassBasePoint W F (P i) := by
  intro i
  have tower : towerArrow K F L ≫ fieldPointArrow K F = fieldPointArrow K L := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K F L)
  have h : towerPoints K F L B (mapFieldPoints (π i) (restrictPoints G (fieldPointArrow K F) R)) =
      mapFieldPoints (π i) (restrictPoints G (fieldPointArrow K L) R) := by
    apply Additive.toMul.injective
    change towerArrow K F L ≫ (fieldPointArrow K F ≫ R.toMul) ≫ π i =
      (fieldPointArrow K L ≫ R.toMul) ≫ π i
    rw [← Category.assoc,← Category.assoc,tower]
  apply Point.map_injective (W' := W) (IsScalarTower.toAlgHom K F L)
  rw [cast,h,proj]
  cases P i with
  | zero => rfl
  | some x y h =>
    change Point.some (algebraMap K L x) (algebraMap K L y) _ =
      Point.some (algebraMap F L (algebraMap K F x)) (algebraMap F L (algebraMap K F y)) _
    simp only [← IsScalarTower.algebraMap_apply K F L]
#print axioms chosenJinBaseTower
end Q484.Height
