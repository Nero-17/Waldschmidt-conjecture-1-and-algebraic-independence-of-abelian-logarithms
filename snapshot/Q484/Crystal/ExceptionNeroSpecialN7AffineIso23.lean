import Q484.Crystal.ExceptionNeroOriginOpen
import Q484.Crystal.ExceptionNeroSpecialN7ChartIso23

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7AffineIso23
    (V W : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
    [W.IsElliptic] [Infinite W.Point]
    {A Z : Over (Spec (CommRingCat.of L))}
    [GrpObj A] [LocallyOfFiniteType A.hom] [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
    [GrpObj Z] [LocallyOfFiniteType Z.hom] [AlgebraicGeometry.IsReduced Z.left] [IsSeparated Z.hom]
    (e : Over.mk (Spec.algebraMap L V.CoordinateRing) ≅
      Over.mk ((exceptionNeroOriginOpen A).ι ≫ A.hom))
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V)
        (exceptionNeroOriginChart V e) (traceImageComplement _ (exceptionNeroOriginChart_image V e)))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (e₂ : Over.mk (Spec.algebraMap L W.CoordinateRing) ≅
      Over.mk ((exceptionNeroOriginOpen Z).ι ≫ Z.hom))
    (law₂ : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints W)
        (exceptionNeroOriginChart W e₂) (traceImageComplement _ (exceptionNeroOriginChart_image W e₂)))
      ∀ {x y u v : L} (p : W.Nonsingular x y) (q : W.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (b : V.Point ≃+ W.Point)
    (hb : TraceRationalMap b.toAddMonoidHom)
    (hi : TraceRationalMap b.symm.toAddMonoidHom) :
    ∃ n : A ≅ Z, ∀ x : T ⟶ A,
      (traceCurveChord W (exceptionNeroOriginChart W e₂)
        (exceptionNeroOriginChart_image W e₂) law₂ (x ≫ n.hom)).toAdd =
      b (traceCurveChord V (exceptionNeroOriginChart V e)
        (exceptionNeroOriginChart_image V e) law x).toAdd :=
  traceChartIso23 V (exceptionNeroOriginChart V e) (exceptionNeroOriginChart_image V e)
    law W (exceptionNeroOriginChart W e₂) (exceptionNeroOriginChart_image W e₂) law₂ b hb hi

#print axioms specialN7AffineIso23
end Q484.Crystal.NeroFirstCopy
