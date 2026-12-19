import Q484.Crystal.ExceptionNeroChordFormula
import Q484.Crystal.ExceptionNeroSpecialN7ChartAct

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy

theorem firstDeuringRealChordN7 {L : Type*} [Field L] [DecidableEq L]
    {V : WeierstrassCurve.Affine L} {x y u v : L}
    (p : V.Nonsingular x y) (q : V.Nonsingular u v) (hx : x ≠ u) :
    ∃ r : V.Nonsingular (V.addX x u ((y - v) / (x - u)))
        (V.addY x u y ((y - v) / (x - u))),
      Point.some x y p + Point.some u v q = Point.some _ _ r := by
  have hs : V.slope x u y v = (y - v) / (x - u) := slope_of_X_ne hx
  rw [← hs]
  refine ⟨nonsingular_add p q (fun e => hx e.1), ?_⟩
  rw [Point.add_of_X_ne hx]

variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem firstDeuringRealChordChartN7
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (formula : let read := fun (P : V.Point) (hp : P ≠ 0) =>
        exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨P,hp⟩) ≫ j
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → ∀ r : V.Nonsingular (V.addX x u ((y - v) / (x - u)))
          (V.addY x u y ((y - v) / (x - u))),
        read (Point.some _ _ r) (by intro e; cases e) =
          read (Point.some x y p) (by intro e; cases e) *
          read (Point.some u v q) (by intro e; cases e)) :
    let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
    ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
      x ≠ u → i (Point.some x y p + Point.some u v q) =
        i (Point.some x y p) * i (Point.some u v q) := by
  intro i
  apply chordOfFormula i
  intro x y u v p q hx r
  let e := traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image)
  have read (P : V.Point) (hp : P ≠ 0) : i P =
      exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨P,hp⟩) ≫ j :=
    exceptionNeroOrigin_apply e hp
  rw [read (Point.some _ _ r) (by intro h; cases h),
      read (Point.some x y p) (by intro h; cases h),
      read (Point.some u v q) (by intro h; cases h)]
  exact formula p q hx r

#print axioms firstDeuringRealChordN7
#print axioms firstDeuringRealChordChartN7
end Q484.Crystal.NeroFirstCopy
