import Q484.SignedFull.KatoSeparated28

namespace Q484.Signed

/-- The projections of the Tate module to E[p^n] detect zero. -/
theorem katoTateSeparated28 (p : ℕ) {T E : Type*} [AddCommGroup T] [AddCommGroup E]
    (proj : ℕ → T →+ E)
    (torsion : ∀ n t, (p ^ n : ℕ) • proj n t = 0)
    (detect : ∀ t, (∀ n, proj n t = 0) → t = 0)
    (x : T) (hx : ∀ n : ℕ, ∃ y : T, (p ^ n : ℕ) • y = x) : x = 0 := by
  apply detect
  intro n
  obtain ⟨y,rfl⟩ := hx n
  rw [map_nsmul, torsion]

theorem katoTateSequenceSeparated28 (p : ℕ) {E : Type*} [AddCommGroup E]
    (T : AddSubgroup (ℕ → E))
    (torsion : ∀ (t : T) n, (p ^ n : ℕ) • t.val n = 0)
    (x : T) (hx : ∀ n : ℕ, ∃ y : T, (p ^ n : ℕ) • y = x) : x = 0 := by
  apply Subtype.ext
  funext n
  obtain ⟨y,rfl⟩ := hx n
  exact torsion y n

#print axioms katoTateSeparated28
#print axioms katoTateSequenceSeparated28
end Q484.Signed
