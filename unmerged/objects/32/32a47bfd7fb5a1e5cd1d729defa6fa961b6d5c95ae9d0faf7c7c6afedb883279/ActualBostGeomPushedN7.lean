import Q484.HeightFull.ActualBostAmbientForgetN7
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E F : VectorExtension A)

abbrev ActualBostPushedArrowN7 (L : Type) [Field L] [Algebra K L] :=
  {f : ambientBase E.total L ⟶ ambientBase F.total L //
    IsMonHom f ∧ f ≫ (Over.pullback (fieldSpecMap K L)).map F.projection =
      (Over.pullback (fieldSpecMap K L)).map E.projection}

variable {E F} {T : Over (Spec (.of K))}
def actualBostTestLiftN7 (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total) :
    actualBostTestN7 s ⟶ ambientBase E.total L :=
  Over.homMk (pullback.lift x.left s.left ((Over.w x).trans (Over.w s).symm))
    (pullback.lift_snd _ _ _)

theorem actualBostTestLiftForgetN7 (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total) :
    actualBostAmbientForgetN7 E.total L s (actualBostTestLiftN7 (E:=E) s x) = x :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

theorem actualBostTestLiftMulN7 (s : T ⟶ Over.mk (fieldSpecMap K L)) (x y : T ⟶ E.total) :
    actualBostTestLiftN7 (E:=E) s (x*y) =
      actualBostTestLiftN7 (E:=E) s x * actualBostTestLiftN7 (E:=E) s y := by
  apply actualBostAmbientInjectiveN7 E.total L s
  rw [actualBostAmbientForgetMulN7,actualBostTestLiftForgetN7,
    actualBostTestLiftForgetN7,actualBostTestLiftForgetN7]

theorem actualBostTestLiftNatN7 {R : Over (Spec (.of K))} (a : R ⟶ T)
    (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total) :
    a.left ≫ (actualBostTestLiftN7 (E:=E) s x).left =
      (actualBostTestLiftN7 (E:=E) (a ≫ s) (a ≫ x)).left := by
  apply pullback.hom_ext
  · simp only [actualBostTestLiftN7,Over.homMk_left,Category.assoc,pullback.lift_fst,Over.comp_left]
  · simp only [actualBostTestLiftN7,Over.homMk_left,Category.assoc,pullback.lift_snd,Over.comp_left]

theorem actualBostPushedProjN7 (f : ActualBostPushedArrowN7 E F L) :
    f.val.left ≫ pullback.fst F.total.hom (fieldSpecMap K L) ≫ F.projection.left =
      pullback.fst E.total.hom (fieldSpecMap K L) ≫ E.projection.left := by
  have h := congrArg (fun g : ambientBase E.total L ⟶ ambientBase A.variety L =>
    g.left ≫ pullback.fst A.variety.hom (fieldSpecMap K L)) f.property.2
  change (f.val.left ≫ ((Over.pullback (fieldSpecMap K L)).map F.projection).left) ≫
      pullback.fst A.variety.hom (fieldSpecMap K L) =
    ((Over.pullback (fieldSpecMap K L)).map E.projection).left ≫
      pullback.fst A.variety.hom (fieldSpecMap K L) at h
  simp only [Category.assoc,Over.pullback_map_left,pullback.lift_fst] at h
  exact h

def actualBostPushedN7 (f : ActualBostPushedArrowN7 E F L) : ActualArrowOver E F L where
  app s x := actualBostAmbientForgetN7 F.total L s (actualBostTestLiftN7 (E:=E) s x ≫ f.val)
  natural a s x := by
    apply Over.OverMorphism.ext
    change a.left ≫ ((actualBostTestLiftN7 (E:=E) s x).left ≫ f.val.left) ≫
        pullback.fst F.total.hom (fieldSpecMap K L) =
      ((actualBostTestLiftN7 (E:=E) (a ≫ s) (a ≫ x)).left ≫ f.val.left) ≫
        pullback.fst F.total.hom (fieldSpecMap K L)
    rw [← actualBostTestLiftNatN7 (E:=E) a s x]
    simp only [Category.assoc]
  mul s x y := by
    haveI : IsMonHom f.val := f.property.1
    rw [actualBostTestLiftMulN7,MonObj.mul_comp,actualBostAmbientForgetMulN7]
  proj s x := by
    apply Over.OverMorphism.ext
    change (((actualBostTestLiftN7 (E:=E) s x).left ≫ f.val.left) ≫
      pullback.fst F.total.hom (fieldSpecMap K L)) ≫ F.projection.left = x.left ≫ E.projection.left
    simp only [Category.assoc,actualBostPushedProjN7 f]
    rw [← Category.assoc]
    exact congrArg (fun t => t ≫ E.projection.left) (pullback.lift_fst _ _ _)

#print axioms actualBostPushedN7
end
end Q484.HeightFull
