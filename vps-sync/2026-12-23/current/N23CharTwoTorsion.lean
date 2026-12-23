import Mathlib

namespace Q484
open WeierstrassCurve.Affine

variable {k : Type*} [Field k] [CharP k 2] [DecidableEq k]
    (Y : WeierstrassCurve k) [Y.IsElliptic]

private theorem n23_self_inverse_line {x y : k} (h : Y.toAffine.Nonsingular x y)
    (hs : -Point.some x y h = Point.some x y h) : Y.a₁ * x + Y.a₃ = 0 := by
  rw [Point.neg_some] at hs
  have hy := (Point.some.inj hs).2
  change -y - Y.a₁ * x - Y.a₃ = y at hy
  have htwo : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  linear_combination -hy - y * htwo

theorem n23_char_two_torsion_unique (P Q : Y.toAffine.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hp2 : (2 : ℕ) • P = 0) (hq2 : (2 : ℕ) • Q = 0) :
    P = Q := by
  rw [two_nsmul] at hp2 hq2
  have sp : -P = P := neg_eq_of_add_eq_zero_left hp2
  have sq : -Q = Q := neg_eq_of_add_eq_zero_left hq2
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v g =>
      have hx := n23_self_inverse_line Y h sp
      have hu := n23_self_inverse_line Y g sq
      have ha : Y.a₁ ≠ 0 := by
        intro hz
        have hz' : Y.a₃ = 0 := by simpa [hz] using hx
        apply Y.isUnit_Δ.ne_zero
        simp [Y.Δ_of_char_two, hz, hz']
      have he : x = u := mul_left_cancel₀ ha (add_right_cancel (hx.trans hu.symm))
      exact ((Point.X_eq_iff (h₁ := h) (h₂ := g)).mp he).elim id (fun e => e.trans sq)

theorem n23_char_two_torsion_card :
    Finite {P : Y.toAffine.Point // (2 : ℕ) • P = 0} ∧
    Nat.card {P : Y.toAffine.Point // (2 : ℕ) • P = 0} ≤ 2 := by
  classical
  let f : {P : Y.toAffine.Point // (2 : ℕ) • P = 0} → Bool :=
    fun P => if P.val = 0 then false else true
  have hf : Function.Injective f := by
    intro P Q h
    apply Subtype.ext
    by_cases hp : P.val = 0
    · by_cases hq : Q.val = 0
      · exact hp.trans hq.symm
      · simp [f,hp,hq] at h
    · by_cases hq : Q.val = 0
      · simp [f,hp,hq] at h
      · exact n23_char_two_torsion_unique Y P.val Q.val hp hq P.property Q.property
  exact ⟨Finite.of_injective f hf, by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf⟩

#print axioms n23_char_two_torsion_unique
#print axioms n23_char_two_torsion_card
end Q484
