import Q484.Crystal.ExceptionNeroSpecialN7ChartPoint
import Q484.Crystal.ExceptionNeroSpecialN7PointExt
import Q484.Crystal.ExceptionNeroSpecialN7Functor
import Q484.Crystal.ExceptionNeroChartEnd
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7ChartUnique [AlgebraicGeometry.IsReduced (A ⊗ A).left] [LocallyOfFiniteType (A ⊗ A).hom]
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (s : traceEndRing V) :
    ∃! F : A ⟶ A, IsMonHom F ∧ ∀ x : T ⟶ A,
      (traceCurveChord V j image law (x ≫ F)).toAdd =
        s.val (traceCurveChord V j image law x).toAdd := by
  exact specialN7ChartPointUnique V (traceCurveChord V j image law) s (traceChartEnd V j image law s)

#print axioms specialN7ChartUnique
end Q484.Crystal.NeroFirstCopy

