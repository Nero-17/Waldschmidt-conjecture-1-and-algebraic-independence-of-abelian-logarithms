import Q484.HeightFull.SigmaPeriods

namespace Q484.Height


/-- DLMF 23.2.17 uses half-periods. Here periods and quasi are the full
periods and full zeta increments. The quotient formula is used only off
the lattice. Simplicity is the standard zero statement of §23.2(ii). -/
def rankSigmaSource : Prop :=
  ∀ L : PeriodPair, ∃ (σ : ℂ → ℂ) (periods quasi : ℤ × ℤ →+ ℂ),
    Differentiable ℂ σ ∧ deriv σ 0 = 1 ∧ (∀ z, σ (-z) = -σ z) ∧
    (∀ z, σ z = 0 ↔ z ∈ L.lattice) ∧ (∀ z ∈ L.lattice, deriv σ z ≠ 0) ∧
    (∀ z, z ∈ L.lattice ↔ ∃ a, periods a = z) ∧
    ∀ v : ℤ × ℤ, ∀ z ∉ L.lattice, σ (z + periods v) / σ z =
      (-1 : ℂ) ^ (v.1 + v.2 + v.1*v.2) * Complex.exp (quasi v * (periods v / 2 + z))

theorem rankStandardSigma (L : PeriodPair) (source : rankSigmaSource) :
    ∃ (σ : ℂ → ℂ) (periods quasi : ℤ × ℤ →+ ℂ), SigmaPeriods σ periods quasi ∧
      (∀ z, σ (-z) = -σ z) ∧ (∀ z, σ z = 0 ↔ z ∈ L.lattice) ∧
      (∀ z ∈ L.lattice, ∃ a, periods a = z) := by
  obtain ⟨σ, periods, quasi, hs, one, odd, zeros, simple, lat, shift⟩ := source L
  have zero : σ 0 = 0 := (zeros 0).mpr L.lattice.zero_mem
  have formula (v : ℤ × ℤ) : ∃ k : ℂ, k ≠ 0 ∧ ∀ z,
      σ (z + periods v) = k * Complex.exp (quasi v * z) * σ z := by
    refine ⟨(-1 : ℂ) ^ (v.1 + v.2 + v.1*v.2) * Complex.exp (quasi v * (periods v / 2)),
      mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Complex.exp_ne_zero _), ?_⟩
    intro z
    by_cases hz : z ∈ L.lattice
    · have hv := (lat (periods v)).mpr ⟨v, rfl⟩
      rw [(zeros _).mpr (L.lattice.add_mem hz hv), (zeros _).mpr hz, mul_zero]
    · have h := (div_eq_iff (mt (zeros z).mp hz)).mp (shift v z hz)
      rw [mul_add, Complex.exp_add, ← mul_assoc] at h
      exact h
  have h : SigmaPeriods σ periods quasi := ⟨zero, one, fun z hz => simple z ((zeros z).mp hz), hs, formula⟩
  exact ⟨σ, periods, quasi, h, odd, zeros, fun z => (lat z).mp⟩

#print axioms rankStandardSigma
end Q484.Height


