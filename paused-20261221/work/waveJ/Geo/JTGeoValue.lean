import JSGeoSigned
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

theorem JTGeo_value_zpow {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) (q : ℝ) (e : ℤ)
    (ht : ∃ t : K, t ≠ 0 ∧ v t = q⁻¹) :
    ∃ x : K, x ≠ 0 ∧ v x = q ^ (-e) := by
  obtain ⟨t, hn, hv⟩ := ht
  refine ⟨t ^ e, zpow_ne_zero _ hn, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v] at hv ⊢
  rw [map_zpow₀, norm_zpow, hv, inv_zpow, zpow_neg]

theorem JTGeo_signed_multiplier (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (w₀ : InfinitePlace K) (r : InfinitePlace K → ℝ)
    (e : FinitePlace K → I → ℤ) (q : FinitePlace K → Ideal (𝓞 K))
    (hq : ∀ v ∈ s, 1 < (Ideal.absNorm (q v) : ℝ))
    (ht₀ : ∀ v ∈ s, ∃ t : K, t ≠ 0 ∧ v t = (Ideal.absNorm (q v) : ℝ)⁻¹)
    (inter : ∀ v ∈ s, ∀ i j, ∃ x : K,
      v (x - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i) ∧
      v (x - center j v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v j))
    (hp : ∀ w, 0 < r w)
    (ht : Real.log ((∏ v ∈ s, (Ideal.absNorm (q v) : ℝ) ^
         (Finset.univ.sup' Finset.univ_nonempty (e v))) ^ (finrank ℚ K : ℝ)⁻¹) +
      ballThreshold K ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) :
    ∃ ξ : K, (∀ v ∉ s, v ξ ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (ξ - center i v) ≤ (Ideal.absNorm (q v) : ℝ) ^ (-e v i)) ∧
      ‖w₀.embedding ξ - 1 / 2‖ ≤ r w₀ ∧
      ∀ w : InfinitePlace K, w ≠ w₀ → ‖w.embedding ξ‖ ≤ r w := by
  exact JSGeo_signed_multiplier h K I s center w₀ r e q hq
    (fun i v hv => JTGeo_value_zpow v _ (e v i) (ht₀ v hv)) inter hp ht

#print axioms JTGeo_signed_multiplier
end Q484.Refs25
