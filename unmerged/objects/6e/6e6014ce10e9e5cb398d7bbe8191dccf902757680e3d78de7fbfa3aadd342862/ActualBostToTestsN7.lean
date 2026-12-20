import Q484.HeightFull.ActualBostAmbientForgetN7
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} (U : VectorExtension (actualBostGeomBaseN7 A L))
  (F : VectorExtension A)

abbrev ActualBostGeometricArrowN7 :=
  {f : U.total ⟶ ambientBase F.total L //
    IsMonHom f ∧ f ≫ (Over.pullback (fieldSpecMap K L)).map F.projection = U.projection}

abbrev ActualBostTestArrowN7 :=
  ActualBostGeomHomN7 U (fun s => actualBostGeomBaseMapN7 A L s) F

variable {U F}

theorem actualBostProjectedN7 (f : U.total ⟶ ambientBase F.total L)
    (hf : f ≫ (Over.pullback (fieldSpecMap K L)).map F.projection = U.projection) :
    f.left ≫ pullback.fst F.total.hom (fieldSpecMap K L) ≫ F.projection.left =
      U.projection.left ≫ pullback.fst A.variety.hom (fieldSpecMap K L) := by
  have h := congrArg (fun g : U.total ⟶ ambientBase A.variety L =>
    g.left ≫ pullback.fst A.variety.hom (fieldSpecMap K L)) hf
  change (f.left ≫ ((Over.pullback (fieldSpecMap K L)).map F.projection).left) ≫ _ = _ at h
  simp only [Category.assoc,Over.pullback_map_left,pullback.lift_fst] at h
  exact h

def actualBostToTestsN7 (f : ActualBostGeometricArrowN7 U F) : ActualBostTestArrowN7 U F where
  app s x := actualBostAmbientForgetN7 F.total L s (x ≫ f.val)
  natural a s x := by
    apply Over.OverMorphism.ext
    change a.left ≫ (x.left ≫ f.val.left) ≫ pullback.fst _ _ =
      ((a.left ≫ x.left) ≫ f.val.left) ≫ pullback.fst _ _
    simp only [Category.assoc]
  mul s x y := by
    haveI : IsMonHom f.val := f.property.1
    rw [MonObj.mul_comp,actualBostAmbientForgetMulN7]
  proj s x := by
    apply Over.OverMorphism.ext
    change ((x.left ≫ f.val.left) ≫ pullback.fst F.total.hom (fieldSpecMap K L)) ≫ F.projection.left =
      (x.left ≫ U.projection.left) ≫ pullback.fst A.variety.hom (fieldSpecMap K L)
    simp only [Category.assoc,actualBostProjectedN7 f.val f.property.2]

theorem actualBostToTestsIdN7 (f : ActualBostGeometricArrowN7 U F) :
    (actualBostGeomYonedaN7 (actualBostToTestsN7 f)).left =
      f.val.left ≫ pullback.fst F.total.hom (fieldSpecMap K L) := by
  change (𝟙 _ ≫ f.val.left) ≫ _ = _
  rw [Category.id_comp]

#print axioms actualBostToTestsN7
end
end Q484.HeightFull
