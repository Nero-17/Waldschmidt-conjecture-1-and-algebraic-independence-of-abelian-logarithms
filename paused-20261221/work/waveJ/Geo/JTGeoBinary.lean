import JTGeoRadius
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25
theorem JTGeo_binary_radius {K : Type} [Field K] [NumberField K]
    (w₀ w : InfinitePlace K) (P Q : ℝ) :
    (if w = w₀ then (2 : ℝ) ^ (P / 3) else (2 : ℝ) ^ (-Q)) =
      Real.exp (Real.log 2 * (if w = w₀ then P / 3 else -Q)) := by
  split <;> exact Real.rpow_def_of_pos (by norm_num) _
#print axioms JTGeo_binary_radius

theorem JTGeo_multiplier_binary_sum (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (w₀ : InfinitePlace K) (hm : w₀.mult = 2) (P Q : ℝ)
    (e : FinitePlace K → I → ℤ) (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hr : ∀ i, ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v i))
    (inter : ∀ v ∈ s, ∀ i j, ∃ x : K,
      v (x - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i) ∧
      v (x - center j v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v j))

    (ht : Real.log ((∏ v ∈ s, (Ideal.absNorm (q v) : ℝ) ^
         (Finset.univ.sup' Finset.univ_nonempty (e v))) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * (Real.log 2 * (if w = w₀ then P / 3 else -Q))) :
    ∃ ξ : K, (∀ v ∉ s, v ξ ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (ξ - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i)) ∧
      ∀ T : InfinitePlace K → ℂ,
      |(∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding ξ * T w).re) - (T w₀).re| ≤
        ∑ w : InfinitePlace K, (w.mult : ℝ) * (if w = w₀ then (2 : ℝ) ^ (P / 3) else (2 : ℝ) ^ (-Q)) * ‖T w‖ := by
  simpa only [JTGeo_binary_radius w₀] using
    JTGeo_multiplier_exp_sum h K I s center w₀ hm
      (fun w => Real.log 2 * (if w = w₀ then P / 3 else -Q))
      e q hq hr inter ht
#print axioms JTGeo_multiplier_binary_sum
end Q484.Refs25
