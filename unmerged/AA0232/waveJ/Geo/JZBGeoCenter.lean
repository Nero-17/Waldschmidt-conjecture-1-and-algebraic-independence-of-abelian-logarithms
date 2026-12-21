import JUGeoCenter
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

/-- Q484, case (2). The local balls in each fibre have one common center. -/
theorem JZBGeo_lambda_inter {K : Type} [Field K] [NumberField K]
    (u v : FinitePlace K) (ξ₀ a : K) {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) :
    ∃ x : K, v (x - (if v = u then ξ₀ * a else 0)) ≤ r ∧
      v (x - (if v = u then ξ₀ * a else 0)) ≤ R := by
  refine ⟨if v = u then ξ₀ * a else 0, ?_, ?_⟩
  · simpa only [sub_self, map_zero] using hr
  · simpa only [sub_self, map_zero] using hR

theorem JZBGeo_lambda_all_places (h : FanWan52)
    (K : Type) [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (u : FinitePlace K) (hu : u ∈ s) (ξ₀ a : K)
    (r : InfinitePlace K → ℝ) (e : FinitePlace K → ℤ)
    (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hval : ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v))
    (hp : ∀ w, 0 < r w)
    (ht : Real.log (((Ideal.absNorm (∏ v ∈ s, q v ^ (e v).toNat) : ℝ) /
        Ideal.absNorm (∏ v ∈ s, q v ^ (-e v).toNat)) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ x : K, u (x - ξ₀ * a) ≤ (Ideal.absNorm (q u) : ℝ) ^ (-e u) ∧
      (∀ v : FinitePlace K, v ≠ u →
        v x ≤ if v ∈ s then (Ideal.absNorm (q v) : ℝ) ^ (-e v) else 1) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x‖ ≤ r w := by
  obtain ⟨x, ho, hi, hw⟩ := JUGeo_lambda_zero_arch h K s u ξ₀ a r e q hq hval hp ht
  refine ⟨x, ?_, ?_, hw⟩
  · simpa using hi u hu
  · intro v hv
    by_cases hs : v ∈ s
    · simpa [hs, hv] using hi v hs
    · simpa [hs] using ho v hs

#print axioms JZBGeo_lambda_all_places
end Q484.Refs25
