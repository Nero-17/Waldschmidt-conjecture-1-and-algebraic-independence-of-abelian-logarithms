import JSGeoMultiplierSum
import JXGeoUniform
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25
theorem JZBGeo_selected_multiplier (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (w₀ : InfinitePlace K) (hm : w₀.mult = 2) (S : Finset (InfinitePlace K)) (P Q D a : ℝ)
    (e : FinitePlace K → I → ℤ) (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hr : ∀ i, ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v i))
    (inter : ∀ v ∈ s, ∀ i j, ∃ x : K,
      v (x - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i) ∧
      v (x - center j v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v j))
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hS : D ^ (-a) ≤ ∑ w ∈ S, (w.mult : ℝ) / finrank ℚ K)
    (ht : Real.log ((∏ v ∈ s, (Ideal.absNorm (q v) : ℝ) ^
         (Finset.univ.sup' Finset.univ_nonempty (e v))) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ (D ^ (-a) * P / 3 - Q) * Real.log 2) :
    ∃ ξ : K, (∀ v ∉ s, v ξ ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (ξ - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i)) ∧
      ∀ T : InfinitePlace K → ℂ,
      |(∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding ξ * T w).re) - (T w₀).re| ≤
        ∑ w : InfinitePlace K, (w.mult : ℝ) * ((2 : ℝ) ^ (if w ∈ S then P / 3 else -Q)) * ‖T w‖ := by
  refine JSGeo_multiplier_real_sum h K I s center w₀ hm
    (fun w => (2 : ℝ) ^ (if w ∈ S then P / 3 else -Q)) e q hq hr inter
    (fun _ => Real.rpow_pos_of_pos (by norm_num) _) ?_
  exact ht.trans (selectedDiscLower S
    (fun w => (w.mult : ℝ) / finrank ℚ K) P Q D a hP hQ
    (by intro w; positivity) (JXGeo_mass K) hS)
#print axioms JZBGeo_selected_multiplier
end Q484.Refs25
