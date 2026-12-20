import Mathlib

namespace Q484.Curve

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem n7_derivation_ratio_ne_zero {D E : Derivation F K K}
    (hD : D ≠ 0) {c : K} (ratio : D = c • E) : c ≠ 0 := by
  intro hc
  exact hD (ratio.trans (by rw [hc, zero_smul]))

theorem n7_chart_normalize_derivation (D : Derivation F K K) (hD : D ≠ 0) :
    ∃ (u c : K) (E : Derivation F K K), E u = 1 ∧ D = c • E ∧ c ≠ 0 := by
  have h : ∃ u : K, D u ≠ 0 := by
    by_contra! h
    apply hD
    ext u
    exact h u
  obtain ⟨u, hu⟩ := h
  have ratio : D = D u • ((D u)⁻¹ • D) := by
    rw [smul_smul, mul_inv_cancel₀ hu, one_smul]
  refine ⟨u, D u, (D u)⁻¹ • D, ?_, ratio, n7_derivation_ratio_ne_zero hD ratio⟩
  change (D u)⁻¹ * D u = 1
  exact inv_mul_cancel₀ hu

theorem n7_chart_witness_of_nonzero_derivation (hk : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hD : D ≠ 0) :
    ∃ u : K, Algebra.trdeg F K ≤ 1 ∧ ∃ E : Derivation F K K, E u = 1 := by
  obtain ⟨u, _, E, hu, _, _⟩ := n7_chart_normalize_derivation D hD
  exact ⟨u, hk, E, hu⟩

end Q484.Curve
