import Q484.Crystal.ExceptionNeroCurveChord

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))
variable (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : 𝟙_ (Over (Spec (CommRingCat.of L))) ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))

theorem traceCurveChord_symm_apply (P : V.Point) (hP : P ≠ 0) :
    (traceCurveChord V j image law).symm (Multiplicative.ofAdd P) =
      exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨P,hP⟩) ≫ j := by
  exact exceptionNeroOrigin_apply
    (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image)) hP

theorem traceCurveChord_apply (P : V.Point) (hP : P ≠ 0) :
    traceCurveChord V j image law
      (exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨P,hP⟩) ≫ j) =
      Multiplicative.ofAdd P := by
  rw [← traceCurveChord_symm_apply V j image law P hP, MulEquiv.apply_symm_apply]

#print axioms traceCurveChord_symm_apply
#print axioms traceCurveChord_apply
end
end Q484.Crystal.NeroFirstCopy
