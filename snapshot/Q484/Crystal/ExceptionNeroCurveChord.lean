import Q484.Crystal.ExceptionNeroCurvePoints
import Q484.Crystal.ExceptionNeroChordX
import Q484.Crystal.ExceptionNeroChartImage

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

def traceCurveChord
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q)) :
    (T ⟶ A) ≃* Multiplicative V.Point :=
  let e := traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image)
  tracePointsOfChart _ (exceptionNeroOrigin_zero e) (exceptionNeroOrigin_bijOn e)
    (chordOfDistinctX (W := V) (exceptionNeroOrigin e) law)

#print axioms traceCurveChord
end
end Q484.Crystal.NeroFirstCopy
