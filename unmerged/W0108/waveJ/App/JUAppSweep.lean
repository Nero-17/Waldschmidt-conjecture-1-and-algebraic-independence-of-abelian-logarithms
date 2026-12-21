import JTAppSweep

namespace Q484.JAppHetero
open Finset

variable {P S J I : Type} [Fintype P] [Fintype S]
  [DecidableEq P] [DecidableEq S]

theorem exists_loss_le_outside
    (x : P → S → ℝ) (B : Finset P) (C : Finset S) (K : ℝ)
    (hx : ∀ p u, 0 ≤ x p u)
    (hsum : ∑ p, ∑ u, x p u ≤ K)
    (hP : (univ \ B).Nonempty) (hS : (univ \ C).Nonempty) :
    ∃ p ∉ B, ∃ u ∉ C, x p u ≤ K /
      (((Fintype.card P - B.card : ℕ) : ℝ) *
       ((Fintype.card S - C.card : ℕ) : ℝ)) := by
  have hp : (univ \ B).card = Fintype.card P - B.card := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ]
  have hu : (univ \ C).card = Fintype.card S - C.card := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ]
  rw [← hp, ← hu]
  have hd : 0 < ((univ \ B).card : ℝ) * ((univ \ C).card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr hP))
      (Nat.cast_pos.mpr (card_pos.mpr hS))
  by_contra! h
  have hlt :
      (∑ _p ∈ univ \ B, ∑ _u ∈ univ \ C,
        K / (((univ \ B).card : ℝ) * ((univ \ C).card : ℝ))) <
      ∑ p ∈ univ \ B, ∑ u ∈ univ \ C, x p u := by
    apply sum_lt_sum_of_nonempty hP
    intro p hp'
    apply sum_lt_sum_of_nonempty hS
    intro u hu'
    exact h p (mem_sdiff.mp hp').2 u (mem_sdiff.mp hu').2
  have heq :
      (∑ _p ∈ univ \ B, ∑ _u ∈ univ \ C,
        K / (((univ \ B).card : ℝ) * ((univ \ C).card : ℝ))) = K := by
    simp only [sum_const, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm _ (K / _), div_mul_cancel₀ _ hd.ne']
  rw [heq] at hlt
  apply (not_lt_of_ge hsum)
  refine hlt.trans_le ?_
  calc
    _ ≤ ∑ p ∈ univ \ B, ∑ u, x p u := by
      apply sum_le_sum
      intro p _
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun u _ _ => hx p u)
    _ ≤ ∑ p, ∑ u, x p u :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun p _ _ => sum_nonneg (fun u _ => hx p u))

theorem exists_loss_lt_outside
    (x : P → S → ℝ) (B : Finset P) (C : Finset S) (K t : ℝ)
    (hx : ∀ p u, 0 ≤ x p u)
    (hsum : ∑ p, ∑ u, x p u ≤ K)
    (hB : B.card < Fintype.card P) (hC : C.card < Fintype.card S)
    (hbudget : K < t * (((Fintype.card P - B.card : ℕ) : ℝ) *
      ((Fintype.card S - C.card : ℕ) : ℝ))) :
    ∃ p ∉ B, ∃ u ∉ C, x p u < t := by
  have hP : (univ \ B).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ B), card_univ]
    exact Nat.sub_pos_of_lt hB
  have hS : (univ \ C).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ C), card_univ]
    exact Nat.sub_pos_of_lt hC
  obtain ⟨p, hp, u, hu, h⟩ :=
    exists_loss_le_outside x B C K hx hsum hP hS
  have hd : 0 < ((Fintype.card P - B.card : ℕ) : ℝ) *
      ((Fintype.card S - C.card : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hB))
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hC))
  exact ⟨p, hp, u, hu, h.trans_lt ((div_lt_iff₀ hd).mpr hbudget)⟩

theorem exists_sq_lt_outside
    (x : P → S → J → ℝ) (B : Finset P) (C : Finset S)
    (s : Finset J) (K t : ℝ)
    (hsum : ∑ p, ∑ u, ∑ j ∈ s, (x p u j)^2 ≤ K)
    (hB : B.card < Fintype.card P) (hC : C.card < Fintype.card S)
    (hbudget : K < t^2 * (((Fintype.card P - B.card : ℕ) : ℝ) *
      ((Fintype.card S - C.card : ℕ) : ℝ))) :
    ∃ p ∉ B, ∃ u ∉ C, ∀ j ∈ s, (x p u j)^2 < t^2 := by
  obtain ⟨p, hp, u, hu, h⟩ :=
    exists_loss_lt_outside (fun p u => ∑ j ∈ s, (x p u j)^2)
      B C K (t^2) (fun p u => sum_nonneg (fun j _ => sq_nonneg _))
      hsum hB hC hbudget
  refine ⟨p, hp, u, hu, ?_⟩
  intro j hj
  exact lt_of_le_of_lt
    (single_le_sum (f := fun i => (x p u i)^2)
      (fun i _ => sq_nonneg _) hj) h

/-- Appendix B, lines 5173–5190. Use the joint pattern array before
sampling, so the same surviving choice controls every entry. -/
theorem joint_tail_outside [Fintype J] (s : Finset I)
    (x : I → P × S × J → ℝ) (A : I → ℝ)
    (hA : ∀ i ∈ s, 0 < A i)
    (hx : ∀ i ∈ s, ∑ j, (x i j)^2 ≤ (A i)^2)
    (B : Finset P) (C : Finset S) (t : ℝ)
    (hB : B.card < Fintype.card P) (hC : C.card < Fintype.card S)
    (hbudget : (∑ i ∈ s, A i)^2 < t^2 *
      (((Fintype.card P - B.card : ℕ) : ℝ) *
       ((Fintype.card S - C.card : ℕ) : ℝ))) :
    ∃ p ∉ B, ∃ u ∉ C, ∀ j : J, (∑ i ∈ s, x i (p,u,j))^2 < t^2 := by
  have ht : (∑ p : P, ∑ u : S, ∑ j : J, (∑ i ∈ s, x i (p,u,j))^2)
      ≤ (∑ i ∈ s, A i)^2 := by
    simpa only [Fintype.sum_prod_type] using chain_sum_sq_finset_le s x A hA hx
  obtain ⟨p, hp, u, hu, h⟩ := exists_sq_lt_outside
    (fun p u j => ∑ i ∈ s, x i (p,u,j)) B C (univ : Finset J)
    ((∑ i ∈ s, A i)^2) t ht hB hC hbudget
  exact ⟨p, hp, u, hu, fun j => h j (mem_univ j)⟩

end Q484.JAppHetero
