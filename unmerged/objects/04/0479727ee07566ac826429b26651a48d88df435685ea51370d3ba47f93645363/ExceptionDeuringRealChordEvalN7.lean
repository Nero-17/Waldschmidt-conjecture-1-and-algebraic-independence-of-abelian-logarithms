import Q484.Crystal.ExceptionDeuringRealChordN7

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3000000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem firstDeuringRealChordEvalN7
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A)
    {x y : L} (p : V.Nonsingular x y) (t : T ⟶ A) :
    (exceptionNeroSpecPoints L V.CoordinateRing
      (traceAffinePoints V ⟨Point.some x y p,Point.some_ne_zero p⟩) ≫ j) = t ↔
    ∃ f : V.CoordinateRing →ₐ[L] L,
      (exceptionNeroSpecPoints L V.CoordinateRing f ≫ j) = t ∧
      f (traceRingCoords V false) = x ∧ f (traceRingCoords V true) = y := by
  let P : {z : V.Point // z ≠ 0} := ⟨Point.some x y p, Point.some_ne_zero p⟩
  have coords := traceAffinePoints_coords V P
  constructor
  · intro h
    exact ⟨traceAffinePoints V P,h,congrFun coords false,congrFun coords true⟩
  · rintro ⟨f,h,hx,hy⟩
    have eq : traceAffinePoints V P = f := by
      apply traceAffineHomExt V
      refine coords.trans ?_
      funext b
      cases b
      · exact hx.symm
      · exact hy.symm
    change (exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V P) ≫ j) = t
    rw [eq]
    exact h

theorem firstDeuringRealChordCoordinatesN7
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (coords : ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v), x ≠ u →
      ∃ f : V.CoordinateRing →ₐ[L] L,
        (exceptionNeroSpecPoints L V.CoordinateRing f ≫ j) =
          (exceptionNeroSpecPoints L V.CoordinateRing
            (traceAffinePoints V ⟨Point.some x y p,Point.some_ne_zero p⟩) ≫ j) *
          (exceptionNeroSpecPoints L V.CoordinateRing
            (traceAffinePoints V ⟨Point.some u v q,Point.some_ne_zero q⟩) ≫ j) ∧
        f (traceRingCoords V false) = V.addX x u ((y - v) / (x - u)) ∧
        f (traceRingCoords V true) = V.addY x u y ((y - v) / (x - u))) :
    let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
    ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
      x ≠ u → i (Point.some x y p + Point.some u v q) =
        i (Point.some x y p) * i (Point.some u v q) := by
  refine firstDeuringRealChordChartN7 V j image ?_
  intro read x y u v p q hx r
  exact (firstDeuringRealChordEvalN7 V j r _).mpr (coords p q hx)

#print axioms firstDeuringRealChordEvalN7
#print axioms firstDeuringRealChordCoordinatesN7
end Q484.Crystal.NeroFirstCopy
