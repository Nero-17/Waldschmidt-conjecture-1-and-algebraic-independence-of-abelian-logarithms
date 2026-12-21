import JSGeoMultiplierSum
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25
theorem JTGeo_multiplier_nonzero (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (w₀ : InfinitePlace K) (hm : w₀.mult = 2) (r : InfinitePlace K → ℝ)
    (e : FinitePlace K → I → ℤ) (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hr : ∀ i, ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v i))
    (inter : ∀ v ∈ s, ∀ i j, ∃ x : K,
      v (x - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i) ∧
      v (x - center j v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v j))
    (hp : ∀ w, 0 < r w)
    (ht : Real.log ((∏ v ∈ s, (Ideal.absNorm (q v) : ℝ) ^
         (Finset.univ.sup' Finset.univ_nonempty (e v))) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ ξ : K, (∀ v ∉ s, v ξ ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (ξ - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i)) ∧
      ∀ T : InfinitePlace K → ℂ,
      (∑ w : InfinitePlace K, (w.mult : ℝ) * r w * ‖T w‖) < |(T w₀).re| →
      (∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding ξ * T w).re) ≠ 0 := by
  obtain ⟨ξ, ho, hi, herr⟩ := JSGeo_multiplier_real_sum h K I s center w₀ hm r e q hq hr inter hp ht
  refine ⟨ξ, ho, hi, ?_⟩
  intro T hsmall hz
  have hlt := (herr T).trans_lt hsmall
  rw [hz, zero_sub, abs_neg] at hlt
  exact (lt_irrefl _) hlt
#print axioms JTGeo_multiplier_nonzero
end Q484.Refs25
