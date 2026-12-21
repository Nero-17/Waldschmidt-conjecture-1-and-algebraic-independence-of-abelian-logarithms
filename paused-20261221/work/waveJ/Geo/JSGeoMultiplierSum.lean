import JSGeoSigned
import JSGeoArchError
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25
theorem JSGeo_multiplier_real_sum (h : FanWan52)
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
      |(∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding ξ * T w).re) - (T w₀).re| ≤
        ∑ w : InfinitePlace K, (w.mult : ℝ) * r w * ‖T w‖ := by
  obtain ⟨ξ, ho, hi, h₀, hw⟩ := JSGeo_signed_multiplier h K I s center w₀ r e q hq hr inter hp ht
  exact ⟨ξ, ho, hi, fun T => multiplier_real_part_error w₀ hm ξ T r h₀ hw⟩
#print axioms JSGeo_multiplier_real_sum
end Q484.Refs25
