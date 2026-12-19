import Q484.HeightFull.ActualBostGeomPushedN7
import Q484.HeightFull.ActualBostGeomEquivN7
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}
  (f : ActualArrowOver E F L)

abbrev actualBostFactorSourceN7 (E : VectorExtension A) (L : Type) [Field L] [Algebra K L] :=
  Over.mk ((ambientBase E.total L).hom ≫ fieldSpecMap K L)

def actualBostFactorSN7 (E : VectorExtension A) (L : Type) [Field L] [Algebra K L] :
    actualBostFactorSourceN7 E L ⟶ Over.mk (fieldSpecMap K L) :=
  Over.homMk (ambientBase E.total L).hom rfl

def actualBostFactorXN7 (E : VectorExtension A) (L : Type) [Field L] [Algebra K L] :
    actualBostFactorSourceN7 E L ⟶ E.total :=
  Over.homMk (pullback.fst E.total.hom (fieldSpecMap K L)) pullback.condition

def actualBostFactorMapN7 : ambientBase E.total L ⟶ ambientBase F.total L :=
  actualBostTestLiftN7 (E:=F) (actualBostFactorSN7 E L)
    (f.app (actualBostFactorSN7 E L) (actualBostFactorXN7 E L))

theorem actualBostFactorEvalN7 {T : Over (Spec (.of K))}
    (s : T ⟶ Over.mk (fieldSpecMap K L)) (u : actualBostTestN7 s ⟶ ambientBase E.total L) :
    actualBostAmbientForgetN7 F.total L s (u ≫ actualBostFactorMapN7 f) =
      f.app s (actualBostAmbientForgetN7 E.total L s u) := by
  let j : T ⟶ actualBostFactorSourceN7 E L := Over.homMk u.left (by
    change u.left ≫ (ambientBase E.total L).hom ≫ fieldSpecMap K L = T.hom
    rw [← Category.assoc, Over.w]
    exact Over.w s)
  have hj : j ≫ actualBostFactorSN7 E L = s := Over.OverMorphism.ext (Over.w u)
  have h := f.natural j (actualBostFactorSN7 E L) (actualBostFactorXN7 E L)
  rw [hj] at h
  refine Eq.trans ?_ h
  apply Over.OverMorphism.ext
  change (u.left ≫ (actualBostFactorMapN7 f).left) ≫ pullback.fst F.total.hom (fieldSpecMap K L) =
    u.left ≫ (f.app (actualBostFactorSN7 E L) (actualBostFactorXN7 E L)).left
  rw [Category.assoc]
  exact congrArg (fun t => u.left ≫ t)
    (congrArg (fun t : actualBostFactorSourceN7 E L ⟶ F.total => t.left)
      (actualBostTestLiftForgetN7 (E:=F) (actualBostFactorSN7 E L)
        (f.app (actualBostFactorSN7 E L) (actualBostFactorXN7 E L))))

theorem actualBostFactorMonN7 : IsMonHom (actualBostFactorMapN7 f) := by
  apply isMonHom_of_additive
  intro R x y
  let T := Over.mk (R.hom ≫ fieldSpecMap K L)
  let s : T ⟶ Over.mk (fieldSpecMap K L) := Over.homMk R.hom rfl
  change (x.toMul * y.toMul) ≫ actualBostFactorMapN7 f =
    (x.toMul ≫ actualBostFactorMapN7 f) * (y.toMul ≫ actualBostFactorMapN7 f)
  apply actualBostAmbientInjectiveN7 F.total L s
  rw [actualBostAmbientForgetMulN7, actualBostFactorEvalN7, actualBostFactorEvalN7,
    actualBostFactorEvalN7, actualBostAmbientForgetMulN7, f.mul]

theorem actualBostFactorRealizeProjH23Factor :
    actualBostFactorMapN7 f ≫ (Over.pullback (fieldSpecMap K L)).map F.projection =
      (Over.pullback (fieldSpecMap K L)).map E.projection := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change ((actualBostFactorMapN7 f).left ≫ ((Over.pullback (fieldSpecMap K L)).map F.projection).left) ≫
      pullback.fst A.variety.hom (fieldSpecMap K L) =
      ((Over.pullback (fieldSpecMap K L)).map E.projection).left ≫
      pullback.fst A.variety.hom (fieldSpecMap K L)
    simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst]
    rw [← Category.assoc]
    have h := congrArg (fun t : actualBostFactorSourceN7 E L ⟶ A.variety => t.left)
      (f.proj (actualBostFactorSN7 E L) (actualBostFactorXN7 E L))
    simp only [actualBostFactorMapN7, actualBostTestLiftN7, Over.homMk_left, pullback.lift_fst]
    exact h
  · exact (Over.w (actualBostFactorMapN7 f ≫ (Over.pullback (fieldSpecMap K L)).map F.projection)).trans
      (Over.w ((Over.pullback (fieldSpecMap K L)).map E.projection)).symm

def actualBostFactorRealizeN7 : ActualBostPushedArrowN7 E F L :=
  ⟨actualBostFactorMapN7 f, actualBostFactorMonN7 f, actualBostFactorRealizeProjH23Factor f⟩

theorem actualBostFactorRealizeAppN7 {T : Over (Spec (.of K))}
    (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total) :
    actualBostTestLiftN7 (E:=E) s x ≫ (actualBostFactorRealizeN7 f).val =
      actualBostTestLiftN7 (E:=F) s (f.app s x) := by
  apply actualBostAmbientInjectiveN7 F.total L s
  rw [actualBostTestLiftForgetN7 (E:=F)]
  exact (actualBostFactorEvalN7 f s (actualBostTestLiftN7 (E:=E) s x)).trans
    (congrArg (f.app s) (actualBostTestLiftForgetN7 (E:=E) s x))

#print axioms actualBostFactorRealizeN7
#print axioms actualBostFactorRealizeAppN7
end
end Q484.HeightFull
