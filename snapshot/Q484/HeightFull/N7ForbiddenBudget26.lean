import Q484.HeightFull.N7BadUnion25

namespace Q484.HeightFull
open Finset
open scoped Classical

theorem n7ForbiddenBudget26 {U I : Type} [Fintype I]
    {J : I → Type} [∀ i, Fintype (J i)] {N M : ℕ} [NeZero N] {R : ℝ}
    (mark : U → ∀ i, J i → ZMod N × ZMod N)
    (count : Fintype.card I + 2 + 2 * ∑ i, Fintype.card (J i) ≤ M^2)
    (level : M * ⌊R⌋₊^20 ≤ N) :
    let poles : U → I ⊕ Fin 2 → Finset (ZMod N × ZMod N) := fun u => Sum.elim
      (fun i => insert 0 ((univ.image (mark u i)) ∪ (univ.image (fun j => -mark u i j))))
      (fun _ => {0})
    ∀ u, (∑ i, (poles u i).card) * ⌊R⌋₊^40 ≤ N^2 := by
  classical
  intro poles u
  have marked (i : I) : (poles u (.inl i)).card ≤ 1 + 2 * Fintype.card (J i) := by
    let a := univ.image (mark u i)
    let b := univ.image (fun j => -mark u i j)
    have ha : a.card ≤ Fintype.card (J i) := card_image_le.trans_eq card_univ
    have hb : b.card ≤ Fintype.card (J i) := card_image_le.trans_eq card_univ
    change (insert 0 (a ∪ b)).card ≤ _
    have hu := card_union_le a b
    have hi := card_insert_le (0 : ZMod N × ZMod N) (a ∪ b)
    omega
  have total : (∑ i, (poles u i).card) ≤ M^2 := by
    rw [Fintype.sum_sum_type]
    have h := sum_le_sum (s := univ) (fun i _ => marked i)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one,
      ← Finset.mul_sum] at h
    have hp : (∑ j : Fin 2, (poles u (.inr j)).card) = 2 := by simp [poles]
    rw [hp]
    omega
  refine (Nat.mul_le_mul_right _ total).trans ?_
  have sq := Nat.pow_le_pow_left level 2
  rw [mul_pow, ← pow_mul] at sq
  exact sq

#print axioms n7ForbiddenBudget26
end Q484.HeightFull
