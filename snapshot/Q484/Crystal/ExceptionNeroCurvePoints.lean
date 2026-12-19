import Q484.Crystal.ExceptionNeroCurveChart
import Q484.Crystal.ExceptionNeroAffinePoints

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

def traceCurvePoints
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : ∀ g : T ⟶ A, g.left (IsLocalRing.closedPoint L) ∈ Set.range j.left ↔ g ≠ 1)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j image)
      ∀ x y : V.Point, x ≠ 0 → y ≠ 0 → y ≠ x → y ≠ -x → i (x+y) = i x * i y) :
    (T ⟶ A) ≃* Multiplicative V.Point :=
  traceCurveGroup (traceAffinePoints V) j image law

#print axioms traceCurvePoints
end
end Q484.Crystal.NeroFirstCopy
