import Q484.JointCrystal.JinComparisonRead
import Q484.JointCrystal.Entry75JinBaerPic
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout Q484.Curve
noncomputable section
set_option maxHeartbeats 100000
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


end
end Q484.JointCrystal
