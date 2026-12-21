import Q484.Unnumbered.AppBPriceDirectN7
import Q484.Unnumbered.AppBSpectrumSumN7

namespace Q484.Unnumbered
open Real
open scoped Classical

theorem appBSpectrumActualN7 {m lam E : ℕ} {δ Δ : ℝ} (hΔ : 2 ≤ Δ)
    (accepted : (Σ k : Fin (m+1), Fin k.val → Bool) → Prop)
    (width : {d // accepted d} → ℕ) (hw : ∀ d, width d ≤ lam)
    (j : {d // accepted d} → ℤ)
    (A : ∀ d : {d // accepted d}, (Fin (width d) → Bool) →
      Matrix (Fin (2^E)) (Fin (2^E)) ℝ)
    (C : Matrix (Fin (2^E)) (Fin (2^E)) ℝ)
    (hs : C = ∑ d, ∑ w, (2 : ℝ) ^ j d • A d w)
    (each : ∀ d w, A d w ≠ 0 →
      2 * (log ((A d w).rank : ℝ) / log 2) ≤ 2 * (E : ℝ) - δ * E) :
    C ≠ 0 → ∃ terms : ℕ, 0 < terms ∧ terms < 2^(m+1+lam) ∧
      sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value C) / log 2))) ≤
        2 * (E : ℝ) - δ * E + Δ * Real.logb 2 terms := by
  let weighted := fun z : (Σ d : {d // accepted d}, Fin (width d) → Bool) =>
    (2 : ℝ) ^ j z.1 • A z.1 z.2
  have total : C = ∑ z, weighted z := by
    rw [Fintype.sum_sigma]
    exact hs
  refine appBSpectrumSumN7 (δ := δ) (Δ := Δ)
    (acceptedSelectorCodeN7 accepted width hw) weighted C total ?_
  refine appBPriceDirectN7 weighted C total hΔ ?_
  rintro ⟨d,w⟩ hn
  have nz : A d w ≠ 0 := by
    intro hz
    exact hn (by simp [weighted,hz])
  have scale := realSpectrumScaleN6 rankSpectrumN6 (A d w) (j d)
  simp only [realSpectrumRankN6] at scale
  change 2 * (log (((2 : ℝ) ^ j d • A d w).rank : ℝ) / log 2) ≤ _
  rw [scale]
  exact each d w nz

#print axioms appBSpectrumActualN7
end Q484.Unnumbered
