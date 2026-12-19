import Q484.Crystal.Chord

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {k : Type*} [Field k] {E : WeierstrassCurve.Affine k}

theorem specialChordLine23 {x y u v r s : k} (hx : x ≠ u)
    (h : chordEquations E x y u v r s) :
    let m := (y - v) / (x - u)
    let line := fun t : k => y + m * (t - x)
    line x = y ∧ line u = v ∧ line r = E.negY r s ∧
      x + u + r = m ^ 2 + E.a₁ * m - E.a₂ ∧
      s = E.negY r (line r) := by
  have hd := sub_ne_zero.mpr hx
  obtain ⟨hr, hs⟩ := h
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · field_simp
    <;> ring
  · rw [negY]
    field_simp
    linear_combination hs
  · field_simp
    linear_combination hr
  · rw [negY]
    field_simp
    linear_combination hs

theorem specialChordIntersection23 [DecidableEq k] {x y u v : k}
    (hP : E.Nonsingular x y) (hQ : E.Nonsingular u v) (hx : x ≠ u) :
    let m := (y - v) / (x - u)
    let line := fun t : k => y + m * (t - x)
    ∃ r s : k, ∃ hR : E.Nonsingular r s,
      Point.some x y hP + Point.some u v hQ = Point.some r s hR ∧
      chordEquations E x y u v r s ∧
      line x = y ∧ line u = v ∧ line r = E.negY r s ∧
      x + u + r = m ^ 2 + E.a₁ * m - E.a₂ ∧
      s = E.negY r (line r) := by
  obtain ⟨r, s, hR, hsum, h⟩ := chord_sum_affine hP hQ hx
  exact ⟨r, s, hR, hsum, h, specialChordLine23 hx h⟩

end Q484.Crystal
