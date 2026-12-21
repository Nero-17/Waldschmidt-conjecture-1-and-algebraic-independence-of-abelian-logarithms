import Q484.TraceNext.Application
namespace Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics
theorem arithmeticExactChains {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∀ (b len e₀ : ℕ) (η₀ β E₀ C₀ : ℝ),
    0 < η₀ → 0 ≤ E₀ → 0 ≤ C₀ →
    ∀ᶠ j in atTop,
    boxComplexExcluded M D k α e C b len e₀ η₀ β E₀ C₀ (fun _ => 0) j ∧
    boxFiniteExcluded M D k α p e C E A η exponent b len e₀ η₀ β E₀ C₀ (fun _ => 0) j := by
  obtain ⟨exponent, hpos, both⟩ := arithmeticFromChains hm hd hr hl hk ha ha1 p e C E A η
    hE hη targets data ext flux seed
  refine ⟨exponent, hpos, ?_⟩
  intro b len e₀ η₀ β E₀ C₀ hη₀ hE₀ hC₀
  apply both b len e₀ η₀ β E₀ C₀ (fun _ => 0) hη₀ hE₀ hC₀
  intro c
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  exact Filter.Eventually.of_forall fun i => by simp only [norm_zero]; positivity
end Q484.TraceNext
