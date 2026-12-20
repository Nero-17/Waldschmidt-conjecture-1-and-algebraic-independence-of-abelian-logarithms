import Q484.Curve.ProjectiveCoordinates
namespace Q484.Unnumbered
open Q484.Curve WeierstrassCurve.Projective
variable {F : Type} [Field F] [CharZero F]

private theorem chord_sq (P : Fin 3 → F) (hp : (descentProjective F).Nonsingular P)
    (hz : P 2 ≠ 0) :
    (P 1 / P 2)^2 = (P 0 / P 2)^3 - P 0 / P 2 := by
  have h := ((nonsingular_of_Z_ne_zero hz).mp hp).1
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp [descentProjective, descentCurve, WeierstrassCurve.toProjective] at h
  linear_combination h

private theorem chord_eq (P Q : Fin 3 → F) (hp : P 2 ≠ 0) (hq : Q 2 ≠ 0)
    (hx : P 0 * Q 2 = Q 0 * P 2) (hy : P 1 * Q 2 = Q 1 * P 2) :
    P ≈ Q := by
  symm
  refine ⟨Units.mk0 (Q 2 / P 2) (div_ne_zero hq hp), ?_⟩
  funext i
  change Q 2 / P 2 * P i = Q i
  fin_cases i
  · change Q 2 / P 2 * P 0 = Q 0
    field_simp
    linear_combination hx
  · change Q 2 / P 2 * P 1 = Q 1
    field_simp
    linear_combination hy
  · exact div_mul_cancel₀ _ hp

theorem chord_oppositeN6 (P Q : Fin 3 → F)
    (hP : (descentProjective F).Nonsingular P) (hQ : (descentProjective F).Nonsingular Q)
    (hp : P 2 ≠ 0) (hq : Q 2 ≠ 0) (hd : P 0 * Q 2 - Q 0 * P 2 = 0) :
    P ≈ Q ∨ P ≈ ![Q 0,-Q 1,Q 2] := by
  have hx := sub_eq_zero.mp hd
  have he := chord_sq P hP hp
  rw [(div_eq_div_iff hp hq).mpr hx, ← chord_sq Q hQ hq] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact Or.inl (chord_eq P Q hp hq hx ((div_eq_div_iff hp hq).mp h))
  · rw [← neg_div] at h
    exact Or.inr (chord_eq P ![Q 0,-Q 1,Q 2] hp hq hx ((div_eq_div_iff hp hq).mp h))

#print axioms chord_oppositeN6
end Q484.Unnumbered
