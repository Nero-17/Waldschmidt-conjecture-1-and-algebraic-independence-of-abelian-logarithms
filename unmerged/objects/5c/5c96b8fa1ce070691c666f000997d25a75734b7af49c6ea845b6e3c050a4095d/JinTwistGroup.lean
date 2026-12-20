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
theorem jinTwistKernelRestriction {T : Over (Spec (.of K))}
    (inc : ambientBase T L ⟶ X) (f : X ⟶ ambientBase Y L) (j : T ⟶ Y)
    (hf : inc ≫ f = (F).map j) :
    (G).map inc ≫ jinTwistArrow σ f =
      jinTwistArrow σ (𝟙 (ambientBase T L)) ≫ (F).map j := by
  rw [jinTwistPre,hf,jinTwistPost]
  congr 1

theorem jinTwistQuotient (f : X ⟶ ambientBase Y L) (r : Y ⟶ B)
    (p : X ⟶ ambientBase B L) (hp : f ≫ (F).map r = p) :
    jinTwistArrow σ f ≫ (F).map r = jinTwistArrow σ p := by
  rw [jinTwistPost,hp]

def jinTwistSection (T : Over (Spec (.of K))) :
    ambientBase T L ⟶ jinTwistBase σ (ambientBase T L) :=
  Over.homMk (pullback.lift
    (pullback.lift (pullback.fst T.hom (fieldSpecMap K L))
      (pullback.snd T.hom (fieldSpecMap K L) ≫ (galoisArrow σ).left)
      (by
        have hg : (galoisArrow σ).left ≫ fieldSpecMap K L = fieldSpecMap K L := Over.w _
        rw [pullback.condition,Category.assoc,hg]))
    (pullback.snd T.hom (fieldSpecMap K L))
    (pullback.lift_snd _ _ _)) (pullback.lift_snd _ _ _)

theorem jinTwistSection_right (T : Over (Spec (.of K))) :
    jinTwistSection σ T ≫ jinTwistArrow σ (𝟙 (ambientBase T L)) = 𝟙 _ := by
  apply baseExt
  rw [Over.comp_left,Category.assoc,twistFst,Over.id_left,Category.id_comp,
    Over.id_left,Category.id_comp]
  unfold jinTwistSection
  simp only [Over.homMk_left, pullback.lift_fst_assoc, pullback.lift_fst]

theorem jinTwistKernelActual {T : Over (Spec (.of K))}
    (inc : ambientBase T L ⟶ X) (f : X ⟶ ambientBase Y L) (j : T ⟶ Y)
    (hf : inc ≫ f = (F).map j) :
    (jinTwistSection σ T ≫ (G).map inc) ≫ jinTwistArrow σ f = (F).map j := by
  rw [Category.assoc,jinTwistKernelRestriction σ inc f j hf,← Category.assoc,
    jinTwistSection_right,Category.id_comp]

variable (Y L) [GrpObj Y] [IsCommMonObj Y]
def jinTwistReadMap : schemePoints (ambientBase Y L) (Over.mk (fieldSpecMap L L)) →+
    schemePoints Y (Over.mk (fieldSpecMap K L)) :=
  let h : schemePoints (ambientBase Y L) (fieldSource L) →+
      schemePoints Y (Over.mk (fieldSpecMap K L)) :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (ambientForgetPoint x.toMul))
      (fun a b => congrArg Additive.ofMul (ambientForgetPoint_mul a.toMul b.toMul))
  h.comp (markedSelfEquiv (ambientBase Y L)).symm.toAddMonoidHom

theorem jinTwistReadMap_apply (y : fieldSource L ⟶ ambientBase Y L) :
    jinTwistReadMap L Y (Additive.ofMul (jinFieldPoint y)) =
      Additive.ofMul (ambientForgetPoint y) := by
  have h := (markedSelfEquiv (ambientBase Y L)).symm_apply_apply (Additive.ofMul y)
  exact congrArg (fun x : schemePoints (ambientBase Y L) (fieldSource L) =>
    Additive.ofMul (ambientForgetPoint x.toMul)) h

#print axioms jinTwistHom
#print axioms jinTwistReadMap_apply
end
end Q484.JointCrystal
