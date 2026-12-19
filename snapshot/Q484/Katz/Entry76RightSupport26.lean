import Mathlib
namespace Q484.Katz
open MvPolynomial
theorem right_mul_translate_support25
    {σ K ι κ : Type*} [CommRing K] [Fintype ι] [DecidableEq σ]
    (P : ι → MvPolynomial σ K) (A : Matrix ι κ K)
    (b : κ → K) (j : κ) :
    ((∑ i, P i * C (A i j)) + C (b j)).support ⊆
      insert 0 (Finset.univ.biUnion fun i => (P i).support) := by
  classical
  intro d hd
  by_contra h
  have hd0 : d ≠ 0 := fun e => h (Finset.mem_insert.mpr (.inl e))
  have hn : ∀ i, (P i).coeff d = 0 := by
    intro i
    by_contra hi
    exact h (Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, mem_support_iff.mpr hi⟩)))
  exact (mem_support_iff.mp hd) (by
    have hmul (i : ι) : P i * C (A i j) = A i j • P i := by
      rw [mul_comm, MvPolynomial.smul_eq_C_mul]
    simp [hmul, hn, Ne.symm hd0])

theorem right_mul_translate_card25
    {σ K ι κ : Type*} [CommRing K] [Fintype ι] [DecidableEq σ]
    (P : ι → MvPolynomial σ K) (A : Matrix ι κ K)
    (b : κ → K) (j : κ) :
    ((∑ i, P i * C (A i j)) + C (b j)).support.card ≤
      1 + ∑ i, (P i).support.card := by
  classical
  calc
    _ ≤ (insert 0 (Finset.univ.biUnion fun i => (P i).support)).card :=
      Finset.card_le_card (right_mul_translate_support25 P A b j)
    _ ≤ (Finset.univ.biUnion fun i => (P i).support).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (∑ i, (P i).support.card) + 1 :=
      Nat.add_le_add_right Finset.card_biUnion_le 1
    _ = _ := Nat.add_comm _ _
#print axioms right_mul_translate_card25
end Q484.Katz
