import Q484.Crystal.ExceptionNeroChord

open Filter WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy

theorem chordOfDistinctX {F G : Type*} [Field F] [DecidableEq F] [Mul G]
    {W : WeierstrassCurve.Affine F} (j : W.Point → G)
    (law : ∀ {x y u v : F} (p : W.Nonsingular x y) (q : W.Nonsingular u v),
      x ≠ u → j (Point.some x y p + Point.some u v q) =
        j (Point.some x y p) * j (Point.some u v q)) :
    ∀ P : W.Point, P ≠ 0 → ∀ᶠ Q in cofinite, j (P + Q) = j P * j Q := by
  apply nero_chord_cofinite j
  intro P Q hp hq ne neg
  cases P with
  | zero => exact (hp rfl).elim
  | some x y p =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v q =>
      apply law p q
      intro e
      exact ((Point.X_eq_iff (h₁ := q) (h₂ := p)).mp e.symm).elim ne neg

#print axioms chordOfDistinctX
end Q484.Crystal.NeroFirstCopy
