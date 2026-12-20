import Q484.HeightFull.PullPoints

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry
noncomputable section

variable {S T S' : Scheme.{0}} (X : Over S) [GrpObj X] (Y : Over S') [GrpObj Y]
  (f : T ⟶ S) (g : T ⟶ S')
  (e : (Over.pullback f).obj X ≅ (Over.pullback g).obj Y) [IsMonHom e.hom]
  {U : Scheme.{0}} (t : U ⟶ T) (u : U ⟶ S) (v : U ⟶ S')

def overIsoPoints {P Q : Over T} [GrpObj P] [GrpObj Q] (a : P ≅ Q) [IsMonHom a.hom]
    (W : Over T) : schemePoints P W ≃+ schemePoints Q W where
  toFun x := Additive.ofMul (x.toMul ≫ a.hom)
  invFun y := Additive.ofMul (y.toMul ≫ a.inv)
  left_inv x := by
    apply Additive.toMul.injective
    change (x.toMul ≫ a.hom) ≫ a.inv = x.toMul
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  right_inv y := by
    apply Additive.toMul.injective
    change (y.toMul ≫ a.inv) ≫ a.hom = y.toMul
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp _ _ _)

def genericCompare (hu : t ≫ f = u) (hv : t ≫ g = v) :
    schemePoints X (Over.mk u) ≃+ schemePoints Y (Over.mk v) :=
  (pullPoints X f t u hu).trans
    ((overIsoPoints e (Over.mk t)).trans (pullPoints Y g t v hv).symm)

theorem genericCompare_left (hu : t ≫ f = u) (hv : t ≫ g = v)
    (x : schemePoints X (Over.mk u)) :
    (genericCompare X Y f g e t u v hu hv x).toMul.left =
      ((pullPoints X f t u hu x).toMul.left ≫ e.hom.left) ≫ pullback.fst Y.hom g :=
  pullPoints_symm_left Y g t v hv _

theorem genericCompare_natural (hu : t ≫ f = u) (hv : t ≫ g = v)
    {U' : Scheme.{0}} (t' : U' ⟶ T) (u' : U' ⟶ S) (v' : U' ⟶ S')
    (hu' : t' ≫ f = u') (hv' : t' ≫ g = v')
    (a : Over.mk u' ⟶ Over.mk u) (b : Over.mk v' ⟶ Over.mk v)
    (hab : a.left = b.left) (hat : a.left ≫ t = t') (x : schemePoints X (Over.mk u)) :
    genericCompare X Y f g e t' u' v' hu' hv' (restrictPoints X a x) =
      restrictPoints Y b (genericCompare X Y f g e t u v hu hv x) := by
  have h : (pullPoints X f t' u' hu' (restrictPoints X a x)).toMul.left =
      a.left ≫ (pullPoints X f t u hu x).toMul.left := by
    apply pullback.hom_ext
    · rw [pullPoints_fst,Category.assoc,pullPoints_fst]
      rfl
    · rw [Category.assoc]
      exact (Over.w (pullPoints X f t' u' hu' (restrictPoints X a x)).toMul).trans ((congrArg (a.left ≫ ·) (Over.w (pullPoints X f t u hu x).toMul)).trans hat).symm
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change _ = b.left ≫ (genericCompare X Y f g e t u v hu hv x).toMul.left
  rw [genericCompare_left,genericCompare_left,h,hab]
  simp only [Category.assoc]

end
end Q484.Height


