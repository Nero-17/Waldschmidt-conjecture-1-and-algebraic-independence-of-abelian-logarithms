import JSGeoSigned
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

theorem JTGeo_signed_of_representative (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (w₀ : InfinitePlace K) (r : InfinitePlace K → ℝ)
    (e : FinitePlace K → I → ℤ) (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hr : ∀ i, ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v i))
    (representative : FinitePlace K → K)
    (hcongr : ∀ v ∈ s, ∀ i, v (representative v - center i v) ≤
      (Ideal.absNorm (q v) : ℝ) ^ (-e v i))
    (hp : ∀ w, 0 < r w)
    (ht : Real.log ((∏ v ∈ s, (Ideal.absNorm (q v) : ℝ) ^
         (Finset.univ.sup' Finset.univ_nonempty (e v))) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ ξ : K, (∀ v ∉ s, v ξ ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (ξ - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i)) ∧
      ‖w₀.embedding ξ - 1 / 2‖ ≤ r w₀ ∧
      ∀ w : InfinitePlace K, w ≠ w₀ → ‖w.embedding ξ‖ ≤ r w := by
  exact JSGeo_signed_multiplier h K I s center w₀ r e q hq hr
    (fun v hv i j => ⟨representative v, hcongr v hv i, hcongr v hv j⟩) hp ht

theorem JTGeo_signed_same_center (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : FinitePlace K → K)
    (w₀ : InfinitePlace K) (r : InfinitePlace K → ℝ)
    (e : FinitePlace K → I → ℤ) (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (hr : ∀ i, ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ) ^ (-e v i))
    (hp : ∀ w, 0 < r w)
    (ht : Real.log ((∏ v ∈ s, (Ideal.absNorm (q v) : ℝ) ^
         (Finset.univ.sup' Finset.univ_nonempty (e v))) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ ξ : K, (∀ v ∉ s, v ξ ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (ξ - center v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i)) ∧
      ‖w₀.embedding ξ - 1 / 2‖ ≤ r w₀ ∧
      ∀ w : InfinitePlace K, w ≠ w₀ → ‖w.embedding ξ‖ ≤ r w := by
  refine JTGeo_signed_of_representative h K I s (fun _ => center) w₀ r e q hq hr center ?_ hp ht
  intro v hv i
  rw [sub_self, map_zero]
  exact (zpow_pos (zero_lt_one.trans (hq v hv)) _).le

#print axioms JTGeo_signed_same_center
end Q484.Refs25
