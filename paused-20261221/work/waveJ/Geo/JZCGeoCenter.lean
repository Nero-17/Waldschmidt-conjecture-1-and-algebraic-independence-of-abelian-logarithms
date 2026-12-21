import JZBGeoCenter
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

/-- Q484, case (2), lines 4742–4747. Retain the full congruence and
deduce integrality away from the distinguished place for the same sample. -/
theorem JZCGeo_lambda_integral_away (h : FanWan52)
    (K : Type) [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (u : FinitePlace K) (hu : u ∈ s) (ξ₀ a : K)
    (r : InfinitePlace K → ℝ) (e : FinitePlace K → ℤ)
    (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hval : ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v))
    (he : ∀ v ∈ s, v ≠ u → 0 ≤ e v)
    (hp : ∀ w, 0 < r w)
    (ht : Real.log (((Ideal.absNorm (∏ v ∈ s, q v ^ (e v).toNat) : ℝ) /
        Ideal.absNorm (∏ v ∈ s, q v ^ (-e v).toNat)) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ x : K, u (x - ξ₀ * a) ≤ (Ideal.absNorm (q u) : ℝ) ^ (-e u) ∧
      (∀ v ∈ s, v ≠ u → v x ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v)) ∧
      (∀ v : FinitePlace K, v ≠ u → v x ≤ 1) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x‖ ≤ r w := by
  obtain ⟨x, hu', haway, hw⟩ :=
    JZBGeo_lambda_all_places h K s u hu ξ₀ a r e q hq hval hp ht
  have hi : ∀ v ∈ s, v ≠ u → v x ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v) := by
    intro v hv hne
    simpa only [if_pos hv] using haway v hne
  refine ⟨x, hu', hi, ?_, hw⟩
  intro v hne
  by_cases hv : v ∈ s
  · apply (hi v hv hne).trans
    have hexp : -e v ≤ (0 : ℤ) := neg_nonpos.mpr (he v hv hne)
    simpa only [zpow_zero] using zpow_le_zpow_right₀ (hq v hv).le hexp
  · simpa only [if_neg hv] using haway v hne

#print axioms JZCGeo_lambda_integral_away
end Q484.Refs25
