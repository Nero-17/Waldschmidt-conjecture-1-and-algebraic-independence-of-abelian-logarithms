import JActualHeightShortRadius
namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5400
local instance samplingPowerPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem actualShortPowerSamples (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {S : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) S)
    {I : Type} [Finite I]
    (sample : I → ℚ_[p.val] → bernardiFibre W p × bernardiFibre W p) :
    letI := rankProjectiveTopology W p
    let l := bernardiActualLog W p.val d
    (∀ i, Tendsto (sample i) (𝓝 0) (𝓝 0)) →
    ∀ U ∈ 𝓝 (0 : bernardiFibre W p), ∀ᶠ m : ℕ in atTop, ∀ i,
      (sample i ((p.val : ℚ_[p.val])^m)).1 + (sample i ((p.val : ℚ_[p.val])^m)).2 ∈ U ∧
      l ((sample i ((p.val : ℚ_[p.val])^m)).1 + (sample i ((p.val : ℚ_[p.val])^m)).2) =
        l (sample i ((p.val : ℚ_[p.val])^m)).1 + l (sample i ((p.val : ℚ_[p.val])^m)).2 := by
  letI := rankProjectiveTopology W p
  intro l hs U hU
  obtain ⟨r, hr, h⟩ := actualShortSamplingRadius W p hW d sample hs U hU
  have ht : Tendsto (fun m : ℕ => (p.val : ℚ_[p.val]) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hr)] with m hm
  exact h _ (by simpa only [Metric.mem_ball, dist_zero_right] using hm)

end Q484.Height
