import Q484.JointCrystal.JinTwistBase
import Q484.TangentBase.Group
import Q484.HeightComplex.MarkedSelfEquiv
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) {X Z : Over (Spec (.of L))} {Y B : Over (Spec (.of K))}
local notation "F" => Over.pullback (fieldSpecMap K L)
abbrev jinSigma : Spec (.of L) ⟶ Spec (.of L) := (galoisArrow σ).left
local notation "G" => Over.pullback (jinSigma σ)

instance jinTwistGrp [GrpObj X] : GrpObj (jinTwistBase σ X) :=
  (inferInstance : GrpObj ((G).obj X))
instance jinTwistComm [GrpObj X] [IsCommMonObj X] : IsCommMonObj (jinTwistBase σ X) :=
  (inferInstance : IsCommMonObj ((G).obj X))

private theorem baseExt {P : Over (Spec (.of L))} {a b : P ⟶ ambientBase Y L}
    (e : a.left ≫ pullback.fst Y.hom (fieldSpecMap K L) =
      b.left ≫ pullback.fst Y.hom (fieldSpecMap K L)) : a = b := by
  apply Over.OverMorphism.ext
  exact pullback.hom_ext e ((Over.w a).trans (Over.w b).symm)

@[reassoc] private theorem baseFst {S T : Scheme} (p : S ⟶ T)
    {U V : Over T} (h : U ⟶ V) :
    ((Over.pullback p).map h).left ≫ pullback.fst V.hom p =
      pullback.fst U.hom p ≫ h.left := pullback.lift_fst _ _ _

@[reassoc] private theorem twistFst (f : X ⟶ ambientBase Y L) :
    (jinTwistArrow σ f).left ≫ pullback.fst Y.hom (fieldSpecMap K L) =
      pullback.fst X.hom (galoisArrow σ).left ≫ f.left ≫ pullback.fst Y.hom (fieldSpecMap K L) :=
  pullback.lift_fst _ _ _

theorem jinTwistPre (a : Z ⟶ X) (f : X ⟶ ambientBase Y L) :
    (G).map a ≫ jinTwistArrow σ f = jinTwistArrow σ (a ≫ f) := by
  apply baseExt
  rw [Over.comp_left,Category.assoc,twistFst,baseFst_assoc,twistFst,Over.comp_left,Category.assoc]

theorem jinTwistPost (f : X ⟶ ambientBase Y L) (r : Y ⟶ B) :
    jinTwistArrow σ f ≫ (F).map r = jinTwistArrow σ (f ≫ (F).map r) := by
  apply baseExt
  rw [Over.comp_left,Category.assoc,baseFst,twistFst_assoc,twistFst,Over.comp_left,
    Category.assoc,baseFst]

def jinTwistDescent : F ⋙ G ⟶ F where
  app A := jinTwistArrow σ (𝟙 (ambientBase A L))
  naturality A B r := by
    change (G).map ((F).map r) ≫ jinTwistArrow σ (𝟙 (ambientBase B L)) =
      jinTwistArrow σ (𝟙 (ambientBase A L)) ≫ (F).map r
    rw [jinTwistPre,jinTwistPost]
    congr 1

theorem jinTwistHom [GrpObj X] [GrpObj Y] (f : X ⟶ ambientBase Y L) [IsMonHom f] :
    IsMonHom (jinTwistArrow σ f) := by
  haveI : IsMonHom (jinTwistArrow σ (𝟙 (ambientBase Y L))) :=
    by
      let h : (F).mapMon ⋙ (G).mapMon ⟶ (F).mapMon :=
        Functor.mapMonCompIso.inv ≫ Functor.mapMonNatTrans (jinTwistDescent σ)
      have hh := (h.app (Mon.mk Y)).isMonHom_hom
      change IsMonHom (𝟙 (jinTwistBase σ (ambientBase Y L)) ≫ jinTwistArrow σ (𝟙 (ambientBase Y L))) at hh
      rw [Category.id_comp] at hh
      exact hh
  have h : (G).map f ≫ jinTwistArrow σ (𝟙 (ambientBase Y L)) = jinTwistArrow σ f := by
    rw [jinTwistPre]
    exact congrArg (jinTwistArrow σ) (Category.comp_id f)
  rw [← h]
  infer_instance
#print axioms jinTwistHom
end
end Q484.JointCrystal
