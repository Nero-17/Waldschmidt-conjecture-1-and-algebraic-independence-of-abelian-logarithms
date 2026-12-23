import Mathlib

namespace Q484.Mixed

/- Conditional local step after removal of the unramified extension.
The support indexes nonzero terms of the Eisenstein derivative by the
exponent of the uniformizer. The local realization, the identification
of the different and the Galois ramification divisor remain inputs. -/
theorem u11RadDifferent {R : Type*} [AddCommMonoid R]
    (ord : R → ℕ) (baseOrd : ℕ → ℕ)
    (unequal : ∀ x y, x ≠ 0 → y ≠ 0 → ord x ≠ ord y →
      x + y ≠ 0 ∧ ord (x + y) = min (ord x) (ord y))
    (monoOrd : ∀ a b : ℕ, b ≠ 0 → a ∣ b → baseOrd a ≤ baseOrd b)
    {e n different : ℕ} (_he : 0 < e) (hn : 0 < n) (hed : e ∣ n)
    (support : Finset ℕ) (term : ℕ → R) (coeffOrd : ℕ → ℕ)
    (degree : ∀ i ∈ support, i < e) (leading : e - 1 ∈ support)
    (nonzero : ∀ i ∈ support, term i ≠ 0)
    (weights : ∀ i ∈ support, ord (term i) = i + e * coeffOrd i)
    (monic : coeffOrd (e - 1) = baseOrd e)
    (derivative : different = ord (∑ i ∈ support, term i)) :
    different ≤ e - 1 + e * baseOrd e ∧ different ≤ e - 1 + e * baseOrd n := by
  have residue (i) (hi : i ∈ support) : ord (term i) % e = i := by
    rw [weights i hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (degree i hi)]
  have minimum (s : Finset ℕ) (sub : s ⊆ support) (hs : s.Nonempty) :
      (∑ i ∈ s, term i) ≠ 0 ∧
      (∃ j ∈ s, ord (∑ i ∈ s, term i) = ord (term j)) ∧
      ∀ j ∈ s, ord (∑ i ∈ s, term i) ≤ ord (term j) := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert i s hi ih =>
      have hiS := sub (Finset.mem_insert_self i s)
      rw [Finset.sum_insert hi]
      by_cases h : s.Nonempty
      · have ss : s ⊆ support := fun _ hx => sub (Finset.mem_insert_of_mem hx)
        obtain ⟨hz, ⟨j,hj,hval⟩, hle⟩ := ih ss h
        have hd : ord (term i) ≠ ord (∑ k ∈ s, term k) := by
          rw [hval]
          intro eq
          have hij := congrArg (fun a : ℕ => a % e) eq
          change ord (term i) % e = ord (term j) % e at hij
          rw [residue i hiS, residue j (ss hj)] at hij
          exact hi (hij.symm ▸ hj)
        obtain ⟨nz,eq⟩ := unequal _ _ (nonzero i hiS) hz hd
        refine ⟨nz, ?_, ?_⟩
        · rw [eq]
          rcases le_total (ord (term i)) (ord (∑ k ∈ s, term k)) with hl | hr
          · exact ⟨i, Finset.mem_insert_self _ _, min_eq_left hl⟩
          · exact ⟨j, Finset.mem_insert_of_mem hj, (min_eq_right hr).trans hval⟩
        · intro k hk
          rw [eq]
          rcases Finset.mem_insert.mp hk with rfl | hm
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (hle k hm)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp [nonzero i hiS]
  have low := (minimum support (by exact fun _ h => h) ⟨_, leading⟩).2.2 _ leading
  rw [weights _ leading, monic] at low
  rw [derivative]
  exact ⟨low, low.trans (Nat.add_le_add_left (Nat.mul_le_mul_left e
    (monoOrd e n hn.ne' hed)) _)⟩

#print axioms u11RadDifferent
end Q484.Mixed
