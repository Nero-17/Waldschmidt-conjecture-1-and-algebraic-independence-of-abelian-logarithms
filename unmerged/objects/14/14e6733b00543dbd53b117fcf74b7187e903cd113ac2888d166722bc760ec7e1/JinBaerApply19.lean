import Q484.JointCrystal.JinBaerRead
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

set_option backward.isDefEq.respectTransparency false
theorem jinBaerApply19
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

        (jinReadComparison N r n w y sr' (jinReadMultiply A N) ψ
          (baerPoint N _ a (f z) (h.trans (hf z).symm))) =
        (jinReadComparison N p n u v sq' (jinReadMultiply A N) φ
          (baerPoint N _ a z.val.1 h)) + (jinRowRead (δ ((read).symm a) z.val.2)) := by
  obtain ⟨f,hf,ev⟩ := jinBaerRead A N p s r u v sq sq' φ w y sr sr' ψ F overSum C δ coord
  exact ⟨f,hf,fun a z h => CurveBaerDiagram.add _ (ev a z h)⟩

#print axioms jinBaerApply19
end
end Q484.JointCrystal
