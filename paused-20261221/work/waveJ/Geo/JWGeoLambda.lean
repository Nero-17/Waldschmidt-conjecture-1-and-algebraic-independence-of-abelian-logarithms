import JUGeoCenter
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

theorem JWGeo_log_pos_of_le_exp {x A : ℝ} (hx : 0 ≤ x)
    (h : x ≤ Real.exp A) :
    max 0 (Real.log x) ≤ max 0 A := by
  rcases hx.eq_or_lt with hzero | hpos
  · subst x
    simpa using (le_max_left (0 : ℝ) A)
  · apply max_le_max le_rfl
    exact (Real.log_le_iff_le_exp hpos).mpr h

theorem JWGeo_lambda_arch_log (h : FanWan52)
    (K : Type) [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (u : FinitePlace K) (ξ₀ a : K)
    (r : InfinitePlace K → ℝ) (e : FinitePlace K → ℤ)
    (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hval : ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v))
    (A : InfinitePlace K → ℝ) (hr : ∀ w, r w ≤ Real.exp (A w))
    (hp : ∀ w, 0 < r w)
    (ht : Real.log (((Ideal.absNorm (∏ v ∈ s, q v ^ (e v).toNat) : ℝ) /
        Ideal.absNorm (∏ v ∈ s, q v ^ (-e v).toNat)) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧
      (∀ v ∈ s, v (x - (if v = u then ξ₀ * a else 0)) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v)) ∧
      (∀ w : InfinitePlace K, ‖w.embedding x‖ ≤ r w) ∧
      ∀ w : InfinitePlace K, max 0 (Real.log ‖w.embedding x‖) ≤ max 0 (A w) := by
  obtain ⟨x, ho, hi, hw⟩ := JUGeo_lambda_zero_arch h K s u ξ₀ a r e q hq hval hp ht
  refine ⟨x, ho, hi, hw, ?_⟩
  intro w
  exact JWGeo_log_pos_of_le_exp (norm_nonneg _) ((hw w).trans (hr w))

#print axioms JWGeo_lambda_arch_log
end Q484.Refs25
