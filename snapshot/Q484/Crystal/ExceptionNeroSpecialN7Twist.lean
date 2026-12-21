import Q484.Crystal.TraceEndRing

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve WeierstrassCurve.Affine

theorem specialN7Twist {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Infinite L] [CharP L 3] (W : WeierstrassCurve L) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (i : L) (hi : i ^ 2 = -1)
    (a j : traceEndRing W.toAffine)
    (ha : ∀ x y (h : W.toAffine.Nonsingular x y),
      ∃ h', a.val (.some x y h) = .some (x + 1) y h')
    (hj : ∀ x y (h : W.toAffine.Nonsingular x y),
      ∃ h', j.val (.some x y h) = .some (-x) (i * y) h') :
    (∀ x, j.val (a.val x) = a.val (a.val (j.val x))) ∧
    (∀ x, j.val (j.val x) = -x) := by
  constructor
  · intro P
    cases P with
    | zero =>
      change j.val (a.val 0) = a.val (a.val (j.val 0))
      simp only [map_zero]
    | some x y h =>
      obtain ⟨ha₁, ea₁⟩ := ha x y h
      obtain ⟨_, eja⟩ := hj _ _ ha₁
      obtain ⟨hj₁, ej₁⟩ := hj x y h
      obtain ⟨haj, eaj⟩ := ha _ _ hj₁
      obtain ⟨_, eaaj⟩ := ha _ _ haj
      rw [ea₁, eja, ej₁, eaj, eaaj, Point.some.injEq]
      have hthree : (3 : L) = 0 := by simpa using (CharP.cast_eq_zero L 3)
      exact ⟨by linear_combination -hthree, rfl⟩
  · intro P
    cases P with
    | zero =>
      change j.val (j.val 0) = -(0 : W.toAffine.Point)
      simp only [map_zero, neg_zero]
    | some x y h =>
      obtain ⟨hj₁, ej₁⟩ := hj x y h
      obtain ⟨_, ejj⟩ := hj _ _ hj₁
      rw [ej₁, ejj, Point.neg_some, Point.some.injEq]
      refine ⟨neg_neg x, ?_⟩
      have h₁' : W.toAffine.a₁ = 0 := h₁
      have h₃' : W.toAffine.a₃ = 0 := h₃
      rw [← mul_assoc, ← pow_two, hi, negY, h₁', h₃']
      ring

#print axioms specialN7Twist
end Q484.Crystal.NeroFirstCopy
