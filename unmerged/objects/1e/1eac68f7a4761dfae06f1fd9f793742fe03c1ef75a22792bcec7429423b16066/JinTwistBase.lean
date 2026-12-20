import Q484.Geometry.BasePoints
import Q484.Geometry.Galois
import Q484.JointCrystal.Entry75JinTwistKernel
open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q484.JointCrystal
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1200000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) {X : Over (Spec (.of L))} {Y : Over (Spec (.of K))}

abbrev jinTwistBase (X : Over (Spec (.of L))) : Over (Spec (.of L)) :=
  Over.mk (pullback.snd X.hom (show Spec (.of L) ⟶ Spec (.of L) from (galoisArrow σ).left))

def jinTwistPoint (x : fieldSource L ⟶ X) : fieldSource L ⟶ jinTwistBase σ X :=
  Over.homMk (pullback.lift ((galoisArrow σ).left ≫ x.left) (𝟙 _) (by
    rw [Category.assoc,Over.w,Category.id_comp]
    exact Category.comp_id _)) (pullback.lift_snd _ _ _)

def jinTwistArrow (f : X ⟶ ambientBase Y L) : jinTwistBase σ X ⟶ ambientBase Y L :=
  Over.homMk (pullback.lift
    (pullback.fst X.hom (galoisArrow σ).left ≫ f.left ≫ pullback.fst Y.hom (fieldSpecMap K L))
    (pullback.snd X.hom (galoisArrow σ).left) (by
      rw [Category.assoc,Category.assoc,pullback.condition]
      have hf : f.left ≫ pullback.snd Y.hom (fieldSpecMap K L) = X.hom := Over.w f
      have hg : (galoisArrow σ).left ≫ fieldSpecMap K L = fieldSpecMap K L := Over.w _
      rw [← Category.assoc f.left,hf,← Category.assoc,pullback.condition,Category.assoc,hg]))
    (pullback.lift_snd _ _ _)

theorem jinTwistRead (f : X ⟶ ambientBase Y L) (x : fieldSource L ⟶ X) :
    ambientForgetPoint (jinTwistPoint σ x ≫ jinTwistArrow σ f) =
      galoisArrow σ ≫ ambientForgetPoint (x ≫ f) := by
  apply Over.OverMorphism.ext
  change ((jinTwistPoint σ x).left ≫ (jinTwistArrow σ f).left) ≫
    pullback.fst Y.hom (fieldSpecMap K L) =
      (galoisArrow σ).left ≫ (x.left ≫ f.left) ≫ pullback.fst Y.hom (fieldSpecMap K L)
  have ha : (jinTwistArrow σ f).left ≫ pullback.fst Y.hom (fieldSpecMap K L) =
      pullback.fst X.hom (galoisArrow σ).left ≫ f.left ≫ pullback.fst Y.hom (fieldSpecMap K L) :=
    pullback.lift_fst _ _ _
  have hb : (jinTwistPoint σ x).left ≫ pullback.fst X.hom (galoisArrow σ).left =
      (galoisArrow σ).left ≫ x.left := pullback.lift_fst _ _ _
  rw [Category.assoc,ha,← Category.assoc,hb,Category.assoc,Category.assoc]

theorem jinTwistRead_smul [GrpObj Y] (f : X ⟶ ambientBase Y L) (x : fieldSource L ⟶ X) :
    Additive.ofMul (ambientForgetPoint (jinTwistPoint σ x ≫ jinTwistArrow σ f)) =
      σ • (Additive.ofMul (ambientForgetPoint (x ≫ f)) :
        schemePoints Y (Over.mk (fieldSpecMap K L))) := by
  rw [jinTwistRead]
  rfl
open Q484.Height
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true

def jinFieldPoint {Z : Over (Spec (.of L))} (y : fieldSource L ⟶ Z) :
    Over.mk (fieldSpecMap L L) ⟶ Z :=
  fieldPointArrow L L ≫ y

theorem jinFieldPoint_comp {Z U : Over (Spec (.of L))} (y : fieldSource L ⟶ Z) (g : Z ⟶ U) :
    jinFieldPoint y ≫ g = jinFieldPoint (y ≫ g) := Category.assoc _ _ _

theorem jinTwistBaseEvaluates [GrpObj Y] [GrpObj (ambientBase Y L)]
    (f : X ⟶ ambientBase Y L) (g : jinTwistBase σ X ⟶ ambientBase Y L)
    (read : schemePoints (ambientBase Y L) (Over.mk (fieldSpecMap L L)) →+
      schemePoints Y (Over.mk (fieldSpecMap K L)))
    (hr : ∀ y : fieldSource L ⟶ ambientBase Y L,
      read (Additive.ofMul (jinFieldPoint y)) = Additive.ofMul (ambientForgetPoint y))
    (x : fieldSource L ⟶ X) :
    ∃ t : Over.mk (fieldSpecMap L L) ⟶ jinTwistBase σ X,
      read (Additive.ofMul (t ≫ jinTwistArrow σ f)) =
        σ • (Additive.ofMul (ambientForgetPoint (x ≫ f)) :
          schemePoints Y (Over.mk (fieldSpecMap K L))) ∧
      read (Additive.ofMul (t ≫ g)) =
        Additive.ofMul (ambientForgetPoint (jinTwistPoint σ x ≫ g)) := by
  refine ⟨jinFieldPoint (jinTwistPoint σ x),?_,?_⟩
  · rw [jinFieldPoint_comp,hr]
    exact jinTwistRead_smul σ f x
  · rw [jinFieldPoint_comp,hr]

theorem jinTwistDiagramEvaluates [GrpObj Y] [IsCommMonObj Y] [GrpObj (ambientBase Y L)]
    [IsCommMonObj (ambientBase Y L)] [GrpObj (jinTwistBase σ X)]
    [IsCommMonObj (jinTwistBase σ X)]
    {G T : Over (Spec (.of L))} [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L)
    (p : G ⟶ A.variety) (n : A.variety ⟶ A.variety) [IsMonHom n]
    (u : jinTwistBase σ X ⟶ G) (v : jinTwistBase σ X ⟶ A.variety)
    [IsMonHom v] (sq : IsPullback u v p n) (hp : curveHasSections p)
    (a : T ⟶ G) (ka : IsPullback a (terminal.from T) p (1 : ⊤_ _ ⟶ A.variety))
    (j : T ⟶ ambientBase Y L) [IsMonHom j] (r : ambientBase Y L ⟶ A.variety)
    [IsMonHom r] (kj : IsPullback j (terminal.from T) r (1 : ⊤_ _ ⟶ A.variety))
    (f : X ⟶ ambientBase Y L) (g : jinTwistBase σ X ⟶ ambientBase Y L)
    [IsMonHom (jinTwistArrow σ f)] [IsMonHom g]
    (hf : entry75JinKernelInclusion A p n u v sq a ka ≫ jinTwistArrow σ f = j)
    (hg : entry75JinKernelInclusion A p n u v sq a ka ≫ g = j)
    (overF : jinTwistArrow σ f ≫ r = v) (overG : g ≫ r = v)
    (read : schemePoints (ambientBase Y L) (Over.mk (fieldSpecMap L L)) →+
      schemePoints Y (Over.mk (fieldSpecMap K L)))
    (hr : ∀ y : fieldSource L ⟶ ambientBase Y L,
      read (Additive.ofMul (jinFieldPoint y)) = Additive.ofMul (ambientForgetPoint y))
    (x : fieldSource L ⟶ X) :
    (entry75JinTwistKernel A p n u v sq hp a ka j r kj (jinTwistArrow σ f) g hf hg
      overF overG read).Evaluates
      (σ • (Additive.ofMul (ambientForgetPoint (x ≫ f)) :
        schemePoints Y (Over.mk (fieldSpecMap K L))))
      (Additive.ofMul (ambientForgetPoint (jinTwistPoint σ x ≫ g))) := by
  obtain ⟨t,ht,hg'⟩ := jinTwistBaseEvaluates σ f g read hr x
  exact ⟨Additive.ofMul t,ht,hg'⟩
#print axioms jinTwistDiagramEvaluates
end
end Q484.JointCrystal
