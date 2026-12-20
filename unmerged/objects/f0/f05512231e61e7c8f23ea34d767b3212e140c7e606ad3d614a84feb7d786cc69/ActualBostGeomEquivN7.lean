import Q484.HeightFull.ActualBostToTestsN7
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} {U : VectorExtension (actualBostGeomBaseN7 A L)}
  {F : VectorExtension A}

def actualBostRealizeN7 (q : ActualBostTestArrowN7 U F) : U.total ⟶ ambientBase F.total L :=
  Over.homMk (pullback.lift (actualBostGeomYonedaN7 q).left U.total.hom
    (show (actualBostGeomYonedaN7 q).left ≫ F.total.hom =
      U.total.hom ≫ fieldSpecMap K L from Over.w (actualBostGeomYonedaN7 q)))
    (pullback.lift_snd _ _ _)

theorem actualBostRealizeFstN7 (q : ActualBostTestArrowN7 U F) :
    (actualBostRealizeN7 q).left ≫ pullback.fst F.total.hom (fieldSpecMap K L) =
      (actualBostGeomYonedaN7 q).left := pullback.lift_fst _ _ _

theorem actualBostRealizeAppN7 (q : ActualBostTestArrowN7 U F)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : actualBostTestN7 s ⟶ U.total) :
    actualBostAmbientForgetN7 F.total L s (x ≫ actualBostRealizeN7 q) = q.app s x := by
  rw [← actualBostGeomYonedaAppN7 q s x]
  apply Over.OverMorphism.ext
  change (x.left ≫ (actualBostRealizeN7 q).left) ≫ pullback.fst F.total.hom (fieldSpecMap K L) =
    x.left ≫ (actualBostGeomYonedaN7 q).left
  rw [Category.assoc,actualBostRealizeFstN7]

theorem actualBostRealizeMonN7 (q : ActualBostTestArrowN7 U F) :
    IsMonHom (actualBostRealizeN7 q) := by
  apply isMonHom_of_additive
  intro R x y
  let T := Over.mk (R.hom ≫ fieldSpecMap K L)
  let s : T ⟶ Over.mk (fieldSpecMap K L) := Over.homMk R.hom rfl
  change (x.toMul * y.toMul) ≫ actualBostRealizeN7 q =
    (x.toMul ≫ actualBostRealizeN7 q) * (y.toMul ≫ actualBostRealizeN7 q)
  apply actualBostAmbientInjectiveN7 F.total L s
  rw [actualBostAmbientForgetMulN7,actualBostRealizeAppN7,actualBostRealizeAppN7,
    actualBostRealizeAppN7,q.mul]

theorem actualBostRealizeProjN7 (q : ActualBostTestArrowN7 U F) :
    actualBostRealizeN7 q ≫ (Over.pullback (fieldSpecMap K L)).map F.projection = U.projection := by
  let s := actualBostGeomStructureN7 K U
  let x : actualBostTestN7 s ⟶ U.total := Over.homMk (𝟙 _) (Category.id_comp _)
  have h := q.proj s x
  have he : (actualBostGeomYonedaN7 q).left ≫ F.projection.left =
      U.projection.left ≫ pullback.fst A.variety.hom (fieldSpecMap K L) := by
    have hp := congrArg (fun t : actualBostGeomSourceN7 K U ⟶ A.variety => t.left) h
    change (actualBostGeomYonedaN7 q).left ≫ F.projection.left =
      (𝟙 _ ≫ U.projection.left) ≫ pullback.fst A.variety.hom (fieldSpecMap K L) at hp
    rw [Category.id_comp] at hp
    exact hp
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change ((actualBostRealizeN7 q).left ≫ ((Over.pullback (fieldSpecMap K L)).map F.projection).left) ≫
      pullback.fst A.variety.hom (fieldSpecMap K L) = _
    simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst]
    erw [← Category.assoc, actualBostRealizeFstN7]
    exact he
  · exact (Over.w (actualBostRealizeN7 q ≫ (Over.pullback (fieldSpecMap K L)).map F.projection)).trans
      (Over.w U.projection).symm

def actualBostGeomEquivN7 :
    ActualBostGeometricArrowN7 U F ≃ ActualBostTestArrowN7 U F where
  toFun := actualBostToTestsN7
  invFun q := ⟨actualBostRealizeN7 q,actualBostRealizeMonN7 q,actualBostRealizeProjN7 q⟩
  left_inv f := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (actualBostRealizeFstN7 (actualBostToTestsN7 f)).trans (actualBostToTestsIdN7 f)
    · exact (Over.w (actualBostRealizeN7 (actualBostToTestsN7 f))).trans (Over.w f.val).symm
  right_inv q := by
    apply actualBostGeomYonedaInjectiveN7
    apply Over.OverMorphism.ext
    exact (actualBostToTestsIdN7
      ⟨actualBostRealizeN7 q,actualBostRealizeMonN7 q,actualBostRealizeProjN7 q⟩).trans
      (actualBostRealizeFstN7 q)

#print axioms actualBostGeomEquivN7
end
end Q484.HeightFull
