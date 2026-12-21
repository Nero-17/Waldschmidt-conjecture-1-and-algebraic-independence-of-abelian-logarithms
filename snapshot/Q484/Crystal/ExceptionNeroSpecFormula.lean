import Q484.Crystal.ExceptionNeroSpecChord

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceSpecFormula
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (formula : ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
      x ≠ u → ∀ r : V.Nonsingular (V.addX x u ((y - v) / (x - u)))
        (V.addY x u y ((y - v) / (x - u))),
      traceSpecSome V j r = traceSpecSome V j p * traceSpecSome V j q) :
    let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
    ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
      x ≠ u → ∀ r : V.Nonsingular (V.addX x u ((y - v) / (x - u)))
        (V.addY x u y ((y - v) / (x - u))),
      i (Point.some _ _ r) = i (Point.some x y p) * i (Point.some u v q) := by
  let e := traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image)
  have read {x y : L} (p : V.Nonsingular x y) :
      exceptionNeroOrigin e (Point.some x y p) = traceSpecSome V j p :=
    exceptionNeroOrigin_apply e (x := Point.some x y p) (by intro h; cases h)
  intro i x y u v p q hx r
  exact (read r).trans ((formula p q hx r).trans (congrArg₂ (· * ·) (read p).symm (read q).symm))

#print axioms traceSpecFormula
end Q484.Crystal.NeroFirstCopy
