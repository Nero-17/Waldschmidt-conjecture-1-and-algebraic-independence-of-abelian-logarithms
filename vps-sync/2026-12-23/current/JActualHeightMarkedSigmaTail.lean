import JActualHeightMarkedDerivative
open Filter Topology Asymptotics
namespace Q484.Height
theorem actualSigmaFiveDeriv {K : Type*} [NontriviallyNormedField K]
    (σ : K → K) (h0 : σ 0 = 0)
    (h : (fun z => σ z - z) =O[𝓝 (0 : K)] (fun z => z ^ 5)) :
    HasDerivAt σ 1 0 := by
  obtain ⟨C, hC⟩ := h.bound
  have ht : Tendsto (fun z : K => C * ‖z‖ ^ 4) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun z : K => z) (𝓝 0) (𝓝 0)).norm.pow 4).const_mul C
  have ho : (fun z => σ z - z) =o[𝓝 (0 : K)] (fun z => z) := by
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    filter_upwards [hC, ht.eventually (gt_mem_nhds hε)] with z hz he
    calc
      ‖σ z - z‖ ≤ C * ‖z ^ 5‖ := hz
      _ = C * ‖z‖ ^ 4 * ‖z‖ := by rw [norm_pow]; ring
      _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right he.le (norm_nonneg _)
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  simpa [h0, smul_eq_mul] using ho

theorem actualMarkedSigmaTail {K : Type*} [NontriviallyNormedField K]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (q σ d : K → K) (hq0 : q 0 = 0) (hσ0 : σ 0 = 0)
    (hq : HasDerivAt q 1 0) (hσ : (fun z => σ z - z) =O[𝓝 (0 : K)] (fun z => z ^ 5))
    (hd : ∀ᶠ t in 𝓝[≠] (0 : K), ∃ u : K, ‖u‖ = 1 ∧ d t = t * u) :
    ∀ᶠ t in 𝓝[≠] (0 : K), ‖σ (q t)‖ = ‖d t‖ := by
  filter_upwards [actualMarkedDerivative ultra q σ d hq0 hσ0 hq
    (actualSigmaFiveDeriv σ hσ0 hσ) hd] with t ht
  exact ht.2.2.1
end Q484.Height
