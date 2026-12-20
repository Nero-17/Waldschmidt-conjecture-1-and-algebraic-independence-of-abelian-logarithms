import Q484.Geometry.Points
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section
variable (K : Type) [Field K]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "U" => Over.mk (fieldSpecMap K K)

theorem markedSelfMap : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
  change Spec.map (𝟙 (CommRingCat.of K)) = _
  rw [Spec.map_id]

def markedSelfInverse : O ⟶ U :=
  Over.homMk (𝟙 (Spec (.of K))) (by
    change 𝟙 _ ≫ fieldSpecMap K K = 𝟙 _
    rw [Category.id_comp,markedSelfMap])

variable {K} (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]

def markedSelfEquiv : schemePoints B O ≃+ schemePoints B U where
  toFun := restrictPoints B (fieldPointArrow K K)
  invFun := restrictPoints B (markedSelfInverse K)
  map_add' := map_add _
  left_inv x := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ fieldSpecMap K K ≫ x.toMul.left = x.toMul.left
    rw [markedSelfMap,Category.id_comp,Category.id_comp]
  right_inv x := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change fieldSpecMap K K ≫ 𝟙 _ ≫ x.toMul.left = x.toMul.left
    exact (congrArg (fun f : Spec (.of K) ⟶ Spec (.of K) =>
      f ≫ 𝟙 _ ≫ x.toMul.left) (markedSelfMap K)).trans
      ((Category.id_comp _).trans (Category.id_comp _))

theorem markedSelfEquiv_apply (x : schemePoints B O) :
    markedSelfEquiv B x = restrictPoints B (fieldPointArrow K K) x := rfl

theorem markedSelfEquiv_symm_toMul (x : schemePoints B U) :
    ((markedSelfEquiv B).symm x).toMul = markedSelfInverse K ≫ x.toMul := rfl

theorem markedSelfEquiv_symm_left (x : schemePoints B U) :
    ((markedSelfEquiv B).symm x).toMul.left = x.toMul.left := by
  change 𝟙 _ ≫ x.toMul.left = x.toMul.left
  rw [Category.id_comp]

#print axioms markedSelfEquiv
end
end Q484.Height
