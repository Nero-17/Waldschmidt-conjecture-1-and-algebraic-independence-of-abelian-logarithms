import Q484.Geometry.Points
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry
noncomputable section

variable {S T : Scheme.{0}} (X : Over S) [GrpObj X]
  (f : T ⟶ S) {U : Scheme.{0}} (t : U ⟶ T) (u : U ⟶ S)

def sliceChange (h : t ≫ f = u) : Over.mk u ≅ (Over.map f).obj (Over.mk t) :=
  Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ t ≫ f = u; rw [Category.id_comp,h])

private theorem to_of {X : Type} (x : X) : (Additive.ofMul x).toMul = x := rfl
private theorem to_add {X : Type} [Mul X] (x y : Additive X) : (x + y).toMul = x.toMul * y.toMul := rfl

def pullPoints (h : t ≫ f = u) :
    schemePoints X (Over.mk u) ≃+
      schemePoints ((Over.pullback f).obj X) (Over.mk t) where
  toFun x := Additive.ofMul ((Over.mapPullbackAdj f).homEquiv (Over.mk t) X
    ((sliceChange f t u h).inv ≫ x.toMul))
  invFun y := Additive.ofMul ((sliceChange f t u h).hom ≫
    ((Over.mapPullbackAdj f).homEquiv (Over.mk t) X).symm y.toMul)
  left_inv x := by
    apply Additive.toMul.injective
    simp only [to_of,Equiv.symm_apply_apply,Iso.hom_inv_id_assoc]
  right_inv y := by
    apply Additive.toMul.injective
    simp only [to_of,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  map_add' x y := by
    apply Additive.toMul.injective
    simp only [to_of,to_add,Adjunction.homEquiv_apply,
      Functor.map_mul,MonObj.comp_mul]

theorem pullPoints_symm_left (h : t ≫ f = u)
    (y : schemePoints ((Over.pullback f).obj X) (Over.mk t)) :
    ((pullPoints X f t u h).symm y).toMul.left =
      y.toMul.left ≫ pullback.fst X.hom f := by
  change 𝟙 _ ≫ y.toMul.left ≫ pullback.fst X.hom f = _
  rw [Category.id_comp]

theorem pullPoints_fst (h : t ≫ f = u) (x : schemePoints X (Over.mk u)) :
    (pullPoints X f t u h x).toMul.left ≫ pullback.fst X.hom f = x.toMul.left := by
  rw [← pullPoints_symm_left X f t u h,AddEquiv.symm_apply_apply]

end
end Q484.Height

