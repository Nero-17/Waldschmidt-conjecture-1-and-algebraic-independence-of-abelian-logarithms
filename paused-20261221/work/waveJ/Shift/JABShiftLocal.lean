import Mathlib

namespace Q484.Main
open Finset

theorem shift_certificate_proximity {K I R : Type} [Field K] [Fintype I]
    (ab : K →*₀ ℝ) (pos : ∀ x, 0 ≤ ab x) (arch : Bool)
    (tri : ∀ x y, ab (x+y) ≤ if arch then ab x + ab y else max (ab x) (ab y))
    (t : Finset R) (row : I → R) (inside : ∀ i, row i ∈ t)
    (adj y : I → K) (d : K) (A U : ℝ) (prox : R → ℝ)
    (ident : ∑ i, adj i * d⁻¹ * y i = 1)
    (coef : ∀ i, ab (adj i) ≤ Real.exp A)
    (sectionBound : ∀ i, ab (y i) ≤ Real.exp (U - prox (row i))) :
    ∃ k ∈ t, prox k ≤
      (Real.log (if arch then (Fintype.card I : ℝ) else 1) + A) +
      max 0 (Real.log (ab d⁻¹)) + U := by
  classical
  have hne : (univ : Finset I).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at ident
    exact zero_ne_one ident
  obtain ⟨j, _, hj⟩ := exists_min_image univ (fun i => prox (row i)) hne
  let D := max 0 (Real.log (ab d⁻¹))
  have hd : ab d⁻¹ ≤ Real.exp D := by
    rcases (pos d⁻¹).eq_or_lt with h | h
    · exact h.ge.trans (Real.exp_pos D).le
    exact (Real.log_le_iff_le_exp h).mp (le_max_right _ _)
  let B := Real.exp (A + D + (U - prox (row j)))
  have hb : 0 ≤ B := (Real.exp_pos _).le
  have term (i : I) : ab (adj i * d⁻¹ * y i) ≤ B := by
    unfold B
    rw [map_mul, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul (coef i) hd (pos _) (Real.exp_pos _).le)
      ((sectionBound i).trans (Real.exp_le_exp.mpr
        (sub_le_sub_left (hj i (mem_univ i)) _))) (pos _) (by positivity)
  have bound (s : Finset I) :
      ab (∑ i ∈ s, adj i * d⁻¹ * y i) ≤ (if arch then (s.card : ℝ) else 1) * B := by
    induction s using Finset.induction_on with
    | empty => cases arch <;> simp [hb]
    | @insert i s hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      refine (tri _ _).trans ?_
      cases arch
      · simp only [Bool.false_eq_true, if_false, one_mul] at ih ⊢
        exact max_le (term i) ih
      · simp only [if_true, Nat.cast_add, Nat.cast_one] at ih ⊢
        rw [add_mul, one_mul, add_comm (_ * _) _]
        exact add_le_add (term i) ih
  have h := bound univ
  rw [ident, map_one, card_univ] at h
  have hp : 0 < (if arch then (Fintype.card I : ℝ) else 1) := by
    have hi : 0 < (Fintype.card I : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card I by simpa using card_pos.mpr hne)
    split <;> positivity
  have hl := Real.log_nonneg h
  unfold B at hl
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  refine ⟨row j, inside j, ?_⟩
  unfold D at hl
  linarith

end Q484.Main
