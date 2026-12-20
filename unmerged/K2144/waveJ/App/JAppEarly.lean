import Mathlib

namespace Q484.JAppEarly

/- Appendix A, lines 5000–5008. An alternating character lifts as the
   difference of an upper triangular frequency and its transpose. -/
theorem alternating_frequency_collision {N : ℕ} [NeZero N]
    (c : Fin 3 → Fin 3 → ZMod N)
    (diag : ∀ i, c i i = 0) (skew : ∀ i j, c j i = -c i j)
    (nonzero : ∃ i j, c i j ≠ 0)
    (h : Fin 3 → Fin 3 → ℂ) (symm : ∀ i j, h i j = h j i) :
    ∃ a b : Fin 3 → Fin 3 → ℕ,
      (∀ i j, a i j < N ∧ b i j < N) ∧ a ≠ b ∧
      (∀ i j, (a i j : ZMod N) - (b i j : ZMod N) = c i j) ∧
      (∑ i, ∑ j, (a i j : ℂ) * h i j) =
        ∑ i, ∑ j, (b i j : ℂ) * h i j := by
  let a := fun i j => if i < j then (c i j).val else 0
  have bound (i j : Fin 3) : a i j < N := by
    unfold a
    split
    · exact (c i j).val_lt
    · exact Nat.pos_of_ne_zero (NeZero.ne N)
  have diff (i j : Fin 3) :
      (a i j : ZMod N) - (a j i : ZMod N) = c i j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [a, hij, not_lt_of_ge hij.le]
    · subst j
      simp [diag]
    · simp [a, hij, not_lt_of_ge hij.le, skew i j]
  refine ⟨a, fun i j => a j i, fun i j => ⟨bound i j, bound j i⟩, ?_, diff, ?_⟩
  · intro eq
    obtain ⟨i, j, hn⟩ := nonzero
    have same : a i j = a j i := congrFun (congrFun eq i) j
    exact hn ((diff i j).symm.trans (by rw [same, sub_self]))
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [symm j i]

end Q484.JAppEarly
