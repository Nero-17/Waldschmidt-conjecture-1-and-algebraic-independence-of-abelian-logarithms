import Q484.Unnumbered20.LatticeActualNext

namespace Q484.Height

theorem kernel_divisible_of_completion_projection
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (p : ℕ) (ι : X →+ Y)
    (projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x) :
    ∀ x, ι x = 0 → ∀ n : ℕ, ∃ y : X, (p^n : ℕ) • y = x := by
  intro x hx n
  obtain ⟨r, hr⟩ := projection n
  have h := hr x
  rw [hx, map_zero] at h
  have hmem : x ∈ (p^n • AddMonoidHom.id X : X →+ X).range :=
    (QuotientAddGroup.eq_zero_iff _).mp h.symm
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy⟩

end Q484.Height
