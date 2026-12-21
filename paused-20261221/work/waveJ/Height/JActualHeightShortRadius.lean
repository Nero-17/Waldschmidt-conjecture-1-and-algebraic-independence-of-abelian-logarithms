import Q484.Unnumbered20.ShortZero

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5400
local instance samplingPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem actualShortSamplingRadius (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {S : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) S)
    {I : Type} [Finite I]
    (sample : I → ℚ_[p.val] → bernardiFibre W p × bernardiFibre W p) :
    letI := rankProjectiveTopology W p
    let l := bernardiActualLog W p.val d
    (∀ i, Tendsto (sample i) (𝓝 0) (𝓝 0)) →
    ∀ U ∈ 𝓝 (0 : bernardiFibre W p), ∃ r : ℝ, 0 < r ∧
      ∀ t : ℚ_[p.val], ‖t‖ < r → ∀ i,
        (sample i t).1 + (sample i t).2 ∈ U ∧
        l ((sample i t).1 + (sample i t).2) = l (sample i t).1 + l (sample i t).2 := by
  letI := rankProjectiveTopology W p
  intro l hs U hU
  obtain ⟨cont, law⟩ := rankShortZeroLaw W p hW d
  have add : Tendsto (fun z : bernardiFibre W p × bernardiFibre W p => z.1 + z.2)
      (𝓝 0) (𝓝 0) := by
    simpa using cont.tendsto
  have joint : ∀ᶠ t : ℚ_[p.val] in 𝓝 0, ∀ i,
      (sample i t).1 + (sample i t).2 ∈ U ∧
      l ((sample i t).1 + (sample i t).2) = l (sample i t).1 + l (sample i t).2 := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((add.comp (hs i)).eventually hU).and ((hs i).eventually law)
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp joint
  exact ⟨r, hr, fun t ht => ball (Metric.mem_ball.mpr (by simpa using ht))⟩

end Q484.Height
