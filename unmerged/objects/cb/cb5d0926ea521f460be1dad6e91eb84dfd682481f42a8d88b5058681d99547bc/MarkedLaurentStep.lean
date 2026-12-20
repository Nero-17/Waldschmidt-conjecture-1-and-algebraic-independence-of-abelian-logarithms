import Q484.HeightComplex.MarkedArchLaurent
namespace Q484.Height.FW
open scoped Classical

theorem partialLaurent_step {P : Periods} {S : Finset ℂ} {c : Index → ℂ} {z : ℂ} {M : ℕ}
    (hM : 1 ≤ M) :
    partialLaurent P S c z (M+1) - partialLaurent P S c z M =
      ∑ u ∈ S, c (some (u,M)) * poleTerm P u M z := by
  let f : ℂ → Index := fun u => some (u,M)
  have mem (u : ℂ) (j n : ℕ) :
      some (u,j) ∈ terms S n ↔ (u ≠ 0 ∨ j ≠ 0) ∧ u ∈ S ∧ j < n := by
    simp [terms, Prod.mk.injEq, not_and_or] <;> tauto
  have fresh (u : ℂ) (j : ℕ) : some (u,j) ∈ S.image f ↔ u ∈ S ∧ j = M := by
    simp [f,eq_comm]
  have he : terms S (M+1) = terms S M ∪ S.image f := by
    ext i
    rw [Finset.mem_union]
    rcases i with _ | ⟨u,j⟩
    · simp [terms]
    rw [mem,mem,fresh]
    by_cases h : j = M
    · subst j
      simp [Nat.ne_of_gt hM]
    have hj : j < M+1 ↔ j < M := by omega
    simp [h,hj]
  have hd : Disjoint (terms S M) (S.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact (lt_irrefl M) ((mem u M M).mp hi).2.2
  have hf : Set.InjOn f S := by
    intro x _ y _ h
    exact congrArg Prod.fst (Option.some.inj h)
  unfold partialLaurent
  rw [he,Finset.sum_union hd,add_sub_cancel_left,Finset.sum_image hf]
  apply Finset.sum_congr rfl
  intro u _
  unfold f poleTerm normalized
  ring

#print axioms partialLaurent_step
end Q484.Height.FW

