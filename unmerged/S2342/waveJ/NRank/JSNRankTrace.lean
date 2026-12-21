import JQNRankConjugate
namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Real Filter Q484.Scales IsDedekindDomain
open Q484.Perimeter Asymptotics
open scoped Classical NumberField
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
theorem arithmeticFromOneSidedTiers {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∀ (b len : ℕ) (η₀ β E₀ : ℝ) (initial : ℕ → ℝ),
    0 < η₀ → 0 ≤ E₀ → 
    (∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-c))) →
    ∀ᶠ j in atTop,
    tierComplexExcluded M D k α e C b len η₀ β E₀ initial j ∧
    tierFiniteOneSidedExcluded M D k α p e C E A η exponent b len η₀ β E₀ initial j  := by
  obtain ⟨exponent, hp, both⟩ := arithmeticFromTiers hm hd hr hl hk ha ha1 p e C E A η
    hE hη targets data ext flux seed
  refine ⟨exponent, hp, ?_⟩
  intro b len η₀ β E₀ initial hη₀ hE₀ hinit
  filter_upwards [both b len η₀ β E₀ initial hη₀ hE₀ hinit] with j hj
  exact ⟨hj.1, tierFiniteFromOneSide M D k α p e C E A η exponent b len η₀ β E₀ initial j hj.2⟩
end Q484.TraceNext
