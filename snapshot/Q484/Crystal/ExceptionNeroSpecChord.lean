import Q484.Crystal.ExceptionNeroCurveChord
import Q484.Crystal.ExceptionNeroChordFormula

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

def traceSpecSome (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A)
    {x y : L} (p : V.Nonsingular x y) : T ⟶ A :=
  exceptionNeroSpecPoints L V.CoordinateRing
    (traceAffinePoints V ⟨Point.some x y p, by intro e; cases e⟩) ≫ j

theorem traceSpecChord
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (formula : ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
      x ≠ u → ∀ r : V.Nonsingular (V.addX x u ((y - v) / (x - u)))
        (V.addY x u y ((y - v) / (x - u))),
      traceSpecSome V j r = traceSpecSome V j p * traceSpecSome V j q) :
    let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
    ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
      x ≠ u → i (Point.some x y p + Point.some u v q) =
        i (Point.some x y p) * i (Point.some u v q) := by
  let e := traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image)
  have read {x y : L} (p : V.Nonsingular x y) :
      exceptionNeroOrigin e (Point.some x y p) = traceSpecSome V j p :=
    exceptionNeroOrigin_apply e (x := Point.some x y p) (by intro h; cases h)
  intro i x₀ y₀ u₀ v₀ p₀ q₀ h₀
  refine chordOfFormula (V := V) (exceptionNeroOrigin e) ?_ p₀ q₀ h₀
  intro x y u v p q hx r
  rw [read r, read p, read q]
  exact formula p q hx r

#print axioms traceSpecChord
end
end Q484.Crystal.NeroFirstCopy
