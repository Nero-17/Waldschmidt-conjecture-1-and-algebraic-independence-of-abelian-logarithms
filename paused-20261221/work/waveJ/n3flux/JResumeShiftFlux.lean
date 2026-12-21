import Q484.Main.LogarithmsRankFromATG25
import JN3GridMono

namespace Q484.N3Flux
open Q484.Spectral Q484.Tensor

theorem fixedTensorGridFromATG25
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    {T V : Type*} [Zero T] [Zero V] (evaluate : T → V)
    (hz : evaluate 0 = 0) {target : V} (hne : target ≠ 0)
    {Grid : ℕ → Type*} (test : T → ∀ c, Grid c → Prop)
    (sample : fixedTerminalFlux Q484.OneEquation.ordinaryTargets →
      ∃ H, evaluate H = target ∧ ∃ lower, ∀ c ≥ lower, ∃ g : Grid c, test H c g) :
    fixedTerminalFlux Q484.OneEquation.ordinaryTargets ∧
      ∃ H, H ≠ 0 ∧ evaluate H = target ∧ ∃ lower, ∀ upper ≥ lower,
        ∀ c ≥ upper, ∃ g : Grid c, test H c g := by
  have flux : fixedTerminalFlux Q484.OneEquation.ordinaryTargets := (inputsFromATG25 extension comparison boundary flat).1
  obtain ⟨H, he, lower, hs⟩ := sample flux
  refine ⟨flux, H, ?_, he, lower, fun upper hu =>
    gridThresholdMono (test := test H) hs hu⟩
  intro h
  exact hne (he.symm.trans ((congrArg evaluate h).trans hz))

end Q484.N3Flux
#print axioms Q484.N3Flux.fixedTensorGridFromATG25

namespace Q484.N3Flux
open Q484.Spectral Q484.Tensor

theorem fixedGridOfFinitePrecisionTests
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    {T V : Type*} [Zero T] [Zero V] (evaluate : T → V)
    (hz : evaluate 0 = 0) {target : V} (hne : target ≠ 0)
    {Grid : ℕ → Type*} [∀ c, Fintype (Grid c)]
    {Place : Type*} (test : T → ∀ c, Grid c → Place → ℕ → Prop)
    (sample : fixedTerminalFlux Q484.OneEquation.ordinaryTargets →
      ∃ H, evaluate H = target ∧ ∃ lower, ∀ c ≥ lower, ∀ B : ℕ,
        ∃ g : Grid c, ∀ w n, n ≤ B → test H c g w n) :
    fixedTerminalFlux Q484.OneEquation.ordinaryTargets ∧
      ∃ H, H ≠ 0 ∧ evaluate H = target ∧ ∃ lower, ∀ upper ≥ lower,
        ∀ c ≥ upper, ∃ g : Grid c, ∀ w n, test H c g w n := by
  classical
  apply fixedTensorGridFromATG25 extension comparison boundary flat evaluate hz hne
    (fun H c g => ∀ w n, test H c g w n)
  intro flux
  obtain ⟨H, he, lower, hs⟩ := sample flux
  refine ⟨H, he, lower, ?_⟩
  intro c hc
  by_contra bad
  push Not at bad
  choose w n hn using bad
  obtain ⟨g, hg⟩ := hs c hc (Finset.univ.sup n)
  exact hn g (hg (w g) (n g) (Finset.le_sup (f := n) (Finset.mem_univ g)))

end Q484.N3Flux
