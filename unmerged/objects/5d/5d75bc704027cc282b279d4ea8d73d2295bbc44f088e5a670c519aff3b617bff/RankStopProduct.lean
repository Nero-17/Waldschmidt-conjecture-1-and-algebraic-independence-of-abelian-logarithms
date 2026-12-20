import Q484.Geometry.Abelian
import Q484.Geometry.Galois

import Q484.Rank.PowerExistence
import Q484.Height.WeierstrassAction

namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height Q484.Rank
open CategoryTheory CategoryTheory.Limits Q484.Geometry
open scoped CategoryTheory.MonObj

variable {K L : Type} [Field K] [Field L] [Algebra K L] (A P : AbelianVariety K)
  {I : Type} (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
  (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))

include h in
/-- The universal property of the power on field-valued points. -/
noncomputable def rankStopPowerEquiv : P.pointsOver L ≃+ (I → A.pointsOver L) where
  toFun x i := mapFieldPoints (π i) x
  invFun y := Additive.ofMul (Fan.IsLimit.lift h (fun i => (y i).toMul))
  left_inv x := by
    apply congrArg Additive.ofMul
    exact Fan.IsLimit.hom_ext h _ _ (fun i =>
      Fan.IsLimit.fac h (fun j => x.toMul ≫ π j) i)
  right_inv y := by
    funext i
    exact congrArg Additive.ofMul (Fan.IsLimit.fac h (fun j => (y j).toMul) i)
  map_add' x y := by
    funext i
    exact map_add (mapFieldPoints (π i)) x y

theorem rankStopProduct [DecidableEq K] [DecidableEq L]
    (x : I → A.points) (W : WeierstrassCurve.Affine K) (marks : I → W.Point)
    (identify : A.pointsOver L ≃+ Point (W.baseChange L))
    (gal : ∀ g : L ≃ₐ[K] L, ∀ y : A.pointsOver L,
      identify (g • y) = Point.map (W' := W) g.toAlgHom (identify y))
    (base : ∀ i, identify (A.extend L (x i)) = weierstrassBasePoint W L (marks i)) :
    let prodMark : P.points := Additive.ofMul (Fan.IsLimit.lift h (fun i => (x i).toMul))
    ∃ prodCoord : P.pointsOver L ≃+ (I → Point (W.baseChange L)),
      (∀ g : L ≃ₐ[K] L, ∀ y : P.pointsOver L, ∀ i,
        prodCoord (g • y) i = Point.map (W' := W) g.toAlgHom (prodCoord y i)) ∧
      ∀ i, prodCoord (P.extend L prodMark) i = weierstrassBasePoint W L (marks i) := by
  intro prodMark
  refine ⟨(rankStopPowerEquiv (L:=L) A P π h).trans (AddEquiv.piCongrRight (fun _ => identify)), ?_, ?_⟩
  · intro g y i
    change identify (mapFieldPoints (π i) (g • y)) =
      Point.map (W' := W) g.toAlgHom (identify (mapFieldPoints (π i) y))
    rw [mapFieldPoints_smul, gal]
  · intro i
    refine Eq.trans (congrArg identify ?_) (base i)
    apply Additive.toMul.injective
    change (fieldPointArrow K L ≫ Fan.IsLimit.lift h (fun i => (x i).toMul)) ≫ π i =
      fieldPointArrow K L ≫ (x i).toMul
    rw [Category.assoc]
    exact congrArg (fun t => fieldPointArrow K L ≫ t) (Fan.IsLimit.fac h (fun j => (x j).toMul) i)

#print axioms rankStopProduct
end Q484.HeightFull
