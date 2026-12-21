import Q484.MixedFull.JointFinalAll
namespace Q484.Native1421
theorem emptyAbelianRange {E : Type*} {t : ℕ} (x : Fin 0 → E) (w : Fin t → E) :
    Set.range (Sum.elim x w) = Set.range w := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | inl i => exact Fin.elim0 i
    | inr j => exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Sum.inr j, rfl⟩

theorem emptyAbelianTrdeg {K E : Type} [Field K] [Field E] [Algebra K E]
    {t rank : ℕ} (x : Fin 0 → E) (w : Fin t → E)
    (h : Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim x w))) =
      ↑(0 + rank)) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range w)) = ↑rank := by
  have heq := congrArg (fun s : Set E => Algebra.trdeg K (IntermediateField.adjoin K s))
    (emptyAbelianRange x w)
  rw [Nat.zero_add] at h
  exact heq.symm.trans h
end Q484.Native1421
