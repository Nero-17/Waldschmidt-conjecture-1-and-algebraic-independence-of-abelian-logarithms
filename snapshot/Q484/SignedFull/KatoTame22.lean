import Q484.SignedFull.KatoClear22

namespace Q484.Signed

/-- On rational global classes the trivial tame projection is the
restriction of normalized corestriction. Clear denominators downstairs
before passing to the local group. -/
theorem katoTame22 {p : ℕ} [Fact p.Prime]
    {M H D T U Δ : Type*} [AddCommGroup M] [AddCommGroup H] [AddCommGroup D]
    [AddCommGroup T] [AddCommGroup U] [Group Δ] [Fintype Δ]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) H]
    [Module (PowerSeries ℤ_[p]) D] [Module ℚ_[p] H] [Module ℚ_[p] U]
    (order : Fintype.card Δ = p - 1)
    (act : Δ →* (U ≃ₗ[ℚ_[p]] U))
    (res : H →ₗ[ℚ_[p]] U) (cor : U →ₗ[ℚ_[p]] H)
    (trace : ∀ x, res (cor x) = ∑ σ : Δ, act σ x)
    (degree : ∀ x, cor (res x) = (Fintype.card Δ : ℚ_[p]) • x)
    (positive : U)
    (globalMap : M →ₗ[PowerSeries ℤ_[p]] H)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) globalMap]
    (loc : M →ₗ[PowerSeries ℤ_[p]] D)
    (ι : D →+ T) (rationalLoc : H →+ T)
    (commutes : ∀ x, ι (loc x) = rationalLoc (globalMap x)) :
    let projected := ((↑(p - 1) : ℚ_[p])⁻¹) • ∑ σ : Δ, act σ positive
    let downstairs := ((↑(p - 1) : ℚ_[p])⁻¹) • cor positive
    res downstairs = projected ∧
    (∀ σ : Δ, act σ projected = projected) ∧
    ((↑(p - 1) : ℚ_[p])⁻¹) • cor projected = downstairs ∧
    ∃ (κ : M) (r : ℕ), globalMap κ = (p ^ r : ℕ) • downstairs ∧
      ι (loc κ) = (p ^ r : ℕ) • rationalLoc downstairs := by
  intro projected downstairs
  have hr : res downstairs = projected := by
    dsimp only [downstairs, projected]
    rw [map_smul, trace]
  refine ⟨hr, ?_, ?_, katoClear22 globalMap downstairs loc ι rationalLoc commutes⟩
  · intro σ
    dsimp only [projected]
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ ?_
    intro τ
    change act σ (act τ positive) = act (σ * τ) positive
    rw [map_mul] <;> rfl
  · have hn : (Fintype.card Δ : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Δ ≠ 0)
    rw [← hr, degree, ← order, inv_smul_smul₀ hn]

#print axioms katoTame22
end Q484.Signed
