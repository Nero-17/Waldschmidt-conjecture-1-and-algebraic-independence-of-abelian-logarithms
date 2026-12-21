import Q484.Crystal.ExceptionNeroChordX

open WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy

theorem chordOfFormula {L G : Type*} [Field L] [DecidableEq L] [Mul G]
    {V : WeierstrassCurve.Affine L} (j : V.Point → G)
    (formula : ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
      x ≠ u → ∀ r : V.Nonsingular (V.addX x u ((y - v) / (x - u)))
        (V.addY x u y ((y - v) / (x - u))),
      j (Point.some _ _ r) = j (Point.some x y p) * j (Point.some u v q)) :
    ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
      x ≠ u → j (Point.some x y p + Point.some u v q) =
        j (Point.some x y p) * j (Point.some u v q) := by
  intro x y u v p q hx
  rw [Point.add_of_X_ne hx]
  have h : ∀ r : V.Nonsingular (V.addX x u (V.slope x u y v))
      (V.addY x u y (V.slope x u y v)),
      j (Point.some _ _ r) = j (Point.some x y p) * j (Point.some u v q) := by
    rw [slope_of_X_ne hx]
    exact formula p q hx
  exact h (nonsingular_add p q (fun e => hx e.1))

#print axioms chordOfFormula
end Q484.Crystal.NeroFirstCopy
