import Q484.Crystal.ExceptionNeroSpecialN7ChartIso23
import Q484.Crystal.ExceptionNeroSpecialN7IntegralCM
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {L α : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L] [CharP L 3]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7ChartSource23
    (spec : α → WeierstrassCurve L) [∀ i, (spec i).IsElliptic]
    (D : WeierstrassCurve L) [D.IsElliptic] (hd : D = ⟨0,0,0,-1,0⟩)
    (ss : ∀ i (P : (spec i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (i : α) [Infinite (spec i).toAffine.Point] [Infinite D.toAffine.Point]
    {X : Over (Spec (CommRingCat.of L))} [GrpObj X] [LocallyOfFiniteType X.hom]
    [AlgebraicGeometry.IsReduced X.left] [IsSeparated X.hom]
    (j : Over.mk (Spec.algebraMap L (spec i).toAffine.CoordinateRing) ⟶ X) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ X).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let a := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints (spec i).toAffine) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : (spec i).toAffine.Nonsingular x y) (q : (spec i).toAffine.Nonsingular u v),
        x ≠ u → a (Point.some x y p + Point.some u v q) =
          a (Point.some x y p) * a (Point.some u v q))
    {Y : Over (Spec (CommRingCat.of L))} [GrpObj Y] [LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Y.hom]
    (j₂ : Over.mk (Spec.algebraMap L D.toAffine.CoordinateRing) ⟶ Y) [IsOpenImmersion j₂.left]
    (image₂ : Set.range j₂.left = {(1 : T ⟶ Y).left (IsLocalRing.closedPoint L)}ᶜ)
    (law₂ : let a := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints D.toAffine) j₂ (traceImageComplement j₂ image₂))
      ∀ {x y u v : L} (p : D.toAffine.Nonsingular x y) (q : D.toAffine.Nonsingular u v),
        x ≠ u → a (Point.some x y p + Point.some u v q) =
          a (Point.some x y p) * a (Point.some u v q)) :
    ∃ phi : X ≅ Y, ∀ P : T ⟶ X,
      (traceCurveChord D.toAffine j₂ image₂ law₂ (P ≫ phi.hom)).toAdd =
        specialN7Pick spec D hd ss i (traceCurveChord (spec i).toAffine j image law P).toAdd := by
  have rat := specialN7PickRat spec D hd ss i
  exact traceChartIso23 (spec i).toAffine j image law D.toAffine j₂ image₂ law₂
    (specialN7Pick spec D hd ss i) rat.1 rat.2

#print axioms specialN7ChartSource23
end Q484.Crystal.NeroFirstCopy
