import JKQuot

namespace Q484.Height

/-- The actual completion projections are coordinate maps.  This also
identifies the kernel of the same diagonal without topological assumptions. -/
theorem completion_family_projections {X : Type} [AddCommGroup X] (p : ℕ)
    (families : AddSubgroup (∀ n : ℕ, X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range))
    (diagonal : ∀ x : X, (fun n : ℕ =>
      QuotientAddGroup.mk' (p^n • AddMonoidHom.id X : X →+ X).range x) ∈ families) :
    ∃ ι : X →+ families,
      (∀ n : ℕ, ∃ r : families →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
        ∀ x, r (ι x) = QuotientAddGroup.mk x) ∧
      ∀ x, ι x = 0 ↔ ∀ n : ℕ, x ∈ (p^n • AddMonoidHom.id X : X →+ X).range := by
  obtain ⟨ι, hι, hk⟩ := completion_family_kernel p families diagonal
  refine ⟨ι, ?_, hk⟩
  intro n
  exact ⟨{ toFun := fun y => y.val n
           map_zero' := rfl
           map_add' := fun _ _ => rfl }, fun x => hι x n⟩

end Q484.Height
