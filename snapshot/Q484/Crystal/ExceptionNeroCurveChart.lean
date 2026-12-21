import Q484.Crystal.ExceptionNeroOpenPoints
import Q484.Crystal.ExceptionNeroSpecPoints
import Q484.Crystal.ExceptionNeroChartGroup

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  {V : WeierstrassCurve.Affine L} [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A]
local notation "chartBase" => 𝟙_ (Over (Spec (CommRingCat.of L)))

def traceChartEquiv
    (aff : {x : V.Point // x ≠ 0} ≃ (V.CoordinateRing →ₐ[L] L))
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : ∀ g : chartBase ⟶ A, g.left (IsLocalRing.closedPoint L) ∈ Set.range j.left ↔ g ≠ 1) :
    {x : V.Point // x ≠ 0} ≃ {g : chartBase ⟶ A // g ≠ 1} := by
  letI : Subsingleton ↥(chartBase).left :=
    inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of L)))
  exact aff.trans ((exceptionNeroSpecPoints L V.CoordinateRing).trans
    (exceptionNeroOpenPointsOfRange (T := chartBase) (IsLocalRing.closedPoint L) j image))

def traceCurveGroup
    (aff : {x : V.Point // x ≠ 0} ≃ (V.CoordinateRing →ₐ[L] L))
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : ∀ g : chartBase ⟶ A, g.left (IsLocalRing.closedPoint L) ∈ Set.range j.left ↔ g ≠ 1)
    (law : let i := exceptionNeroOrigin (traceChartEquiv aff j image)
      ∀ x y : V.Point, x ≠ 0 → y ≠ 0 → y ≠ x → y ≠ -x → i (x+y) = i x * i y) :
    (chartBase ⟶ A) ≃* Multiplicative V.Point :=
  traceChartGroup (traceChartEquiv aff j image) law

#print axioms traceCurveGroup
end
end Q484.Crystal.NeroFirstCopy
