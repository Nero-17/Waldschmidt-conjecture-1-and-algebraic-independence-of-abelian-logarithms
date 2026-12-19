import Q484.HeightFull.ActualBostFactorActualN7

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K}

theorem h23FactorGeom (G : VectorExtension (actualBostGeomBaseN7 A L))
    (hu : G.universal)
    (B : ∀ _ : VectorExtension A, VectorExtension (actualBostGeomBaseN7 A L))
    (e : ∀ F, (B F).total ≅ ambientBase F.total L)
    (hom : ∀ F, IsMonHom (e F).hom) (inv : ∀ F, IsMonHom (e F).inv)
    (proj : ∀ F, (e F).hom ≫ (Over.pullback (fieldSpecMap K L)).map F.projection =
      (B F).projection) :
    ∃ q : ∀ F : VectorExtension A, ActualBostGeometricArrowN7 G F,
      ∀ F (g : ActualBostGeometricArrowN7 G F), g = q F := by
  choose f hf using fun F => (hu (B F)).exists
  haveI ih (F : VectorExtension A) : IsMonHom (e F).hom := hom F
  haveI ii (F : VectorExtension A) : IsMonHom (e F).inv := inv F
  haveI im (F : VectorExtension A) : IsMonHom (f F) := by
    apply isMonHom_of_additive
    exact (hf F).2
  have hp (F : VectorExtension A) :
      (f F ≫ (e F).hom) ≫ (Over.pullback (fieldSpecMap K L)).map F.projection =
        G.projection := by
    rw [Category.assoc, proj, (hf F).1]
  refine ⟨fun F => ⟨f F ≫ (e F).hom, inferInstance, hp F⟩, ?_⟩
  · intro F g
    haveI : IsMonHom g.val := g.property.1
    have h : g.val ≫ (e F).inv = f F := by
      refine (hu (B F)).unique ?_ (hf F)
      constructor
      · rw [Category.assoc, ← proj F, Iso.inv_hom_id_assoc]
        exact g.property.2
      · intro T x y
        exact MonObj.mul_comp x.toMul y.toMul (g.val ≫ (e F).inv)
    apply Subtype.ext
    change g.val = f F ≫ (e F).hom
    rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

#print axioms h23FactorGeom
end Q484.HeightFull
