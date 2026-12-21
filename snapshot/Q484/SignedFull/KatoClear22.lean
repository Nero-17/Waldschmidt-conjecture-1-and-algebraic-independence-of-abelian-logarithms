import Mathlib

namespace Q484.Signed

/-- Clear a single positive global class in the trivial tame component
before localizing at the prime. The second equality is the input
`clear` of `specialKato22`, with local class `rationalLoc positive`. -/
theorem katoClear22 {p : ℕ} [Fact p.Prime]
    {M H D T : Type*} [AddCommGroup M] [AddCommGroup H] [AddCommGroup D] [AddCommGroup T]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) H]
    [Module (PowerSeries ℤ_[p]) D]
    (globalMap : M →ₗ[PowerSeries ℤ_[p]] H)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) globalMap]
    (positive : H) (loc : M →ₗ[PowerSeries ℤ_[p]] D)
    (ι : D →+ T) (rationalLoc : H →+ T)
    (commutes : ∀ x, ι (loc x) = rationalLoc (globalMap x)) :
    ∃ (κ : M) (r : ℕ), globalMap κ = (p ^ r : ℕ) • positive ∧
      ι (loc κ) = (p ^ r : ℕ) • rationalLoc positive := by
  obtain ⟨⟨κ, _, r, rfl⟩, hκ⟩ :=
    IsLocalizedModule.surj (.powers (p : PowerSeries ℤ_[p])) globalMap positive
  have h : globalMap κ = (p ^ r : ℕ) • positive := by
    change (p : PowerSeries ℤ_[p]) ^ r • positive = globalMap κ at hκ
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hκ
    exact hκ.symm
  exact ⟨κ, r, h, by rw [commutes, h, map_nsmul]⟩

#print axioms katoClear22
end Q484.Signed
