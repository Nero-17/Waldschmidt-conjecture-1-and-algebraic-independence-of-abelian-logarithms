import JPackSevenSmooth
import JPackSevenActualShell
open MeasureTheory
namespace Q484.PackSeven

theorem smooth_cutoff_tail {d : ℕ} {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f g : Fin d → Ω → ℝ → ℂ) (χ : (Fin d → ℤ) → Fin d → Ω → ℂ)
    (c w : (Fin d → ℤ) → ℂ) (q H K J W : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hχ : ∀ u i ω, ‖χ u i ω‖ = 1) (hχc : ∀ u i, Continuous (χ u i))
    (hf : ∀ i ω, ContDiff ℝ q (f i ω)) (hg : ∀ i ω, ContDiff ℝ q (g i ω))
    (hp : ∀ i ω, Function.Periodic (f i ω * g i ω) 1)
    (hjoint : ∀ i, Continuous (fun p : Ω × ℝ => f i p.1 p.2 * g i p.1 p.2))
    (hfj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q,
      ‖iteratedDeriv k (f i ω) x‖ ≤ (2 : ℝ)^H * B^k)
    (hgj : ∀ i ω, ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∀ k ≤ q, ‖iteratedDeriv k (g i ω) x‖ ≤ B^k)
    (hslice : ∀ u i, c u = ∫ p : Ω × ℝ,
        (f i p.1 p.2 * g i p.1 p.2 * phase (u i) p.2) * χ u i p.1
          ∂(ν.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    (hL : (4 * (⌈4*(B+B)⌉₊ : ℝ) + 1)^d ≤ (2 : ℝ)^W)
    (hw : ∀ n, ∀ u ∈ integerShell d ⌈4*(B+B)⌉₊ n, ‖w u‖ ≤ (2 : ℝ)^K * ((2 : ℝ)^J)^n)
    (hbudget : W+K+H+1 ≤ q) (hslope : J+d+1 ≤ q) :
    Summable (fun n => ‖∑ u ∈ integerShell d ⌈4*(B+B)⌉₊ n, w u * c u‖) ∧
      ‖∑' n, ∑ u ∈ integerShell d ⌈4*(B+B)⌉₊ n, w u * c u‖ ≤ (1/2 : ℝ)^q := by
  refine actual_shell_tail c w q H K J W (B+B) (add_nonneg hB hB) hL hw ?_ hbudget hslope
  intro u i hi
  rw [hslice u i]
  exact smooth_product_decay ν (u i) hi q ((2 : ℝ)^H) B (f i) (g i) (χ u i)
    (hχ u i) (hχc u i) (hf i) (hg i) (hp i) (hjoint i) (hfj i) (hgj i)

end Q484.PackSeven
