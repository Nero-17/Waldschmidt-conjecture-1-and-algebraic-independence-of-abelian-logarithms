import Q484.JointCrystal.JinComparisonRead
import Q484.JointCrystal.Entry75JinBaerPic
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout Q484.Curve
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option quotPrecheck false
section
variable {L D E : Type} [Field L] [AddCommGroup D] [AddCommGroup E]
def jinBaerDiagramRead (C : CurveBaerDiagram L D) (e : D ≃+ E) : CurveBaerDiagram L E :=
  { C with v := e.toAddMonoidHom.comp C.v }

theorem jinBaerEvaluateRead (C : CurveBaerDiagram L D) (e : D ≃+ E)
    {a b c : D} (h : C.Evaluates a b c) :
    (jinBaerDiagramRead C e).Evaluates (e a) (e b) (e c) := by
  obtain ⟨x,h₁,h₂,h₃⟩ := h
  exact ⟨x,congrArg e h₁,congrArg e h₂,congrArg e h₃⟩
end

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {G H R X Z : Over (Spec (.of L))} {Y : Over (Spec (.of K))}
    [GrpObj X] [IsCommMonObj X] [GrpObj H] [IsCommMonObj H]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj G] [IsCommMonObj G]
    [GrpObj R] [IsCommMonObj R] [GrpObj Z] [IsCommMonObj Z]
variable (A : AbelianVariety K) (N : ℕ)
local notation "Base75" => ambientBase A.variety L
local notation "n" => (Over.pullback (fieldSpecMap K L)).map (A.multiplication (N : ℤ))
local notation "m" => (modelBaseObject A L).multiplication (N : ℤ)
local notation "read" => (jinRowRead (B:=A.variety) (L:=L))
variable (p : G ⟶ ambientBase A.variety L) (s : H ⟶ ambientBase A.variety L) (r : R ⟶ ambientBase A.variety L) [IsMonHom p] [IsMonHom s] [IsMonHom r]

theorem jinPointTransport {U D : Type} [AddCommGroup U] [AddCommGroup D]
    {k : ℕ} {q : U →+ D} {a b : D} {x y : U}
    {hx : k • a = q x} {hy : k • b = q y} (ha : a = b) (hu : x = y) :
    baerPoint k q a x hx = baerPoint k q b y hy := by
  subst b
  subst y
  rfl

theorem jinEvalMove {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (C : CurveBaerDiagram L W)
    (g : U ≃+ W) (j : V ≃+ W) {x x' : U} {y y' : V} {c : W}
    (h : C.Evaluates (g x) (j y) c) (h₁ : x = x') (h₂ : y = y') :
    C.Evaluates (g x') (j y') c := by
  subst x'
  subst y'
  exact h

def jinFibreReindex {U V W D E : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup D] [AddCommGroup E]
    (e : U ≃+ V) (d : D ≃+ E) (f : V →+ D) (g : W →+ D) (q : U →+ E)
    (h : ∀ z, d (f z) = q (e.symm z)) :
    baerFibre q (d.toAddMonoidHom.comp g) →+ baerFibre f g :=
  AddMonoidHom.mk' (fun z => ⟨(e z.val.1,z.val.2), by
    change f (e z.val.1) = g z.val.2
    apply d.injective
    rw [h,AddEquiv.symm_apply_apply]
    exact z.property⟩) (by
      intro x y
      apply Subtype.ext
      exact Prod.ext (map_add e x.val.1 y.val.1) rfl)
def jinBaerReadFibre : baerFibre (jinReadProjection p) ((jinRowRead (B:=A.variety) (L:=L)).toAddMonoidHom.comp (mapFieldPoints s)) →+
    baerFibre (mapFieldPoints (L:=L) p) (mapFieldPoints (L:=L) s) :=
  jinFibreReindex (markedSelfEquiv G) (read) (mapFieldPoints p) (mapFieldPoints s) (jinReadProjection p) (jinRowRead_map p)

set_option backward.isDefEq.respectTransparency false
theorem jinBaerRead
    (u : X ⟶ G) (v : X ⟶ ambientBase A.variety L) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p m) (sq' : IsPullback u v p n)
    (φ : X ≅ ambientBase Y L) [IsMonHom φ.hom]
    (w : Z ⟶ R) (y : Z ⟶ ambientBase A.variety L) [IsMonHom w] [IsMonHom y]
    (sr : IsPullback w y r m) (sr' : IsPullback w y r n)
    (ψ : Z ≅ ambientBase Y L) [IsMonHom ψ.hom]
    (F : baerFibre (mapFieldPoints (L:=L) p) (mapFieldPoints (L:=L) s) →+ fieldRows R L)
    (overSum : ∀ z, mapFieldPoints r (F z) = mapFieldPoints p z.val.1)
    (C : CurveBaerDiagram L (fieldRows (ambientBase Y L) L))
    (δ : fieldRows Base75 L → fieldRows H L → fieldRows (ambientBase Y L) L)
    (coord : ∀ a (z : baerFibre (mapFieldPoints (L:=L) p) (mapFieldPoints (L:=L) s)) (h : N • a = mapFieldPoints p z.val.1),
      C.Evaluates
        (curveComparisonPoints (modelBaseObject A L) N r w y sr ψ
          (baerPoint N _ a (F z) (h.trans (overSum z).symm)))
        (curveComparisonPoints (modelBaseObject A L) N p u v sq φ
          (baerPoint N _ a z.val.1 h)) (δ a z.val.2)) :
    ∃ f : baerFibre (jinReadProjection p) ((read).toAddMonoidHom.comp (mapFieldPoints s)) →+
        schemePoints R (fieldSource L),
    ∃ hf : ∀ z, jinReadProjection r (f z) = jinReadProjection p z.val.1,
    ∀ a (z : baerFibre (jinReadProjection p) ((read).toAddMonoidHom.comp (mapFieldPoints s))) (h : N • a = jinReadProjection p z.val.1),
      (jinBaerDiagramRead C jinRowRead).Evaluates
        (jinReadComparison N r n w y sr' (jinReadMultiply A N) ψ
          (baerPoint N _ a (f z) (h.trans (hf z).symm)))
        (jinReadComparison N p n u v sq' (jinReadMultiply A N) φ
          (baerPoint N _ a z.val.1 h)) (jinRowRead (δ ((read).symm a) z.val.2)) := by
  let l := jinBaerReadFibre A p s
  let f := (markedSelfEquiv R).symm.toAddMonoidHom.comp (F.comp l)
  have hl : ∀ z, read (mapFieldPoints p (l z).val.1) = jinReadProjection p z.val.1 := by
    intro z
    rw [jinRowRead_map]
    exact congrArg (jinReadProjection p) ((markedSelfEquiv G).symm_apply_apply z.val.1)
  have hf : ∀ z, jinReadProjection r (f z) = jinReadProjection p z.val.1 := by
    intro z
    exact (jinRowRead_map r (F (l z))).symm.trans ((congrArg read (overSum (l z))).trans (hl z))
  refine ⟨f,hf,?_⟩
  intro a z h
  have ha : N • (read).symm a = mapFieldPoints p (l z).val.1 := by
    apply (read).injective
    rw [map_nsmul,AddEquiv.apply_symm_apply,hl,h]
  have hr := jinComparisonRead A N r w y sr n sr' (jinReadMultiply A N) ψ
    ((read).symm a) (F (l z)) (ha.trans (overSum (l z)).symm)
  have hp := jinComparisonRead A N p u v sq n sq' (jinReadMultiply A N) φ
    ((read).symm a) (l z).val.1 ha
  have hr' : jinRowRead (curveComparisonPoints (modelBaseObject A L) N r w y sr ψ
        (baerPoint N _ ((read).symm a) (F (l z)) (ha.trans (overSum (l z)).symm))) =
      jinReadComparison N r n w y sr' (jinReadMultiply A N) ψ
        (baerPoint N _ a (f z) (h.trans (hf z).symm)) := by
    refine hr.trans (congrArg (jinReadComparison N r n w y sr' (jinReadMultiply A N) ψ) ?_)
    exact Subtype.ext (Prod.ext ((read).apply_symm_apply a) rfl)
  have hp' : jinRowRead (curveComparisonPoints (modelBaseObject A L) N p u v sq φ
        (baerPoint N _ ((read).symm a) (l z).val.1 ha)) =
      jinReadComparison N p n u v sq' (jinReadMultiply A N) φ
        (baerPoint N _ a z.val.1 h) := by
    refine hp.trans (congrArg (jinReadComparison N p n u v sq' (jinReadMultiply A N) φ) ?_)
    exact Subtype.ext (Prod.ext ((read).apply_symm_apply a)
      ((markedSelfEquiv G).symm_apply_apply z.val.1))
  rw [← hr', ← hp']
  exact jinBaerEvaluateRead C jinRowRead (coord _ _ ha)
#print axioms jinBaerRead
end
end Q484.JointCrystal
