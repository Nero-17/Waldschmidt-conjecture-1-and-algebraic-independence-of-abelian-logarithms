import Q484.HeightFull.GenericCompare
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height

open Q484.Geometry
variable {S T S' U : Scheme.{0}}

theorem pullPoints_target {X X' : Over S} [GrpObj X] [GrpObj X']
    (f : T ⟶ S) (t : U ⟶ T) (u : U ⟶ S) (hu : t ≫ f = u)
    (a : X ⟶ X') (x : schemePoints X (Over.mk u)) :
    (pullPoints X' f t u hu (Additive.ofMul (x.toMul ≫ a))).toMul =
      (pullPoints X f t u hu x).toMul ≫ (Over.pullback f).map a := by
  change (Over.mapPullbackAdj f).homEquiv _ _ ((sliceChange f t u hu).inv ≫ x.toMul ≫ a) =
    (Over.mapPullbackAdj f).homEquiv _ _ ((sliceChange f t u hu).inv ≫ x.toMul) ≫ _
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right]

theorem genericCompare_target {X X' : Over S} [GrpObj X] [GrpObj X']
    {Y Y' : Over S'} [GrpObj Y] [GrpObj Y']
    (f : T ⟶ S) (g : T ⟶ S')
    (e : (Over.pullback f).obj X ≅ (Over.pullback g).obj Y) [IsMonHom e.hom]
    (e' : (Over.pullback f).obj X' ≅ (Over.pullback g).obj Y') [IsMonHom e'.hom]
    (t : U ⟶ T) (u : U ⟶ S) (v : U ⟶ S') (hu : t ≫ f = u) (hv : t ≫ g = v)
    (a : X ⟶ X') (b : Y ⟶ Y')
    (comm : (Over.pullback f).map a ≫ e'.hom = e.hom ≫ (Over.pullback g).map b)
    (x : schemePoints X (Over.mk u)) :
    genericCompare X' Y' f g e' t u v hu hv (Additive.ofMul (x.toMul ≫ a)) =
      Additive.ofMul ((genericCompare X Y f g e t u v hu hv x).toMul ≫ b) := by
  apply (pullPoints Y' g t v hv).injective
  apply Additive.toMul.injective
  rw [pullPoints_target]
  simp only [genericCompare, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  change (pullPoints X' f t u hu (Additive.ofMul (x.toMul ≫ a))).toMul ≫ e'.hom =
    ((pullPoints X f t u hu x).toMul ≫ e.hom) ≫ (Over.pullback g).map b
  rw [pullPoints_target, Category.assoc, comm, Category.assoc]

end

end Q484.Height
