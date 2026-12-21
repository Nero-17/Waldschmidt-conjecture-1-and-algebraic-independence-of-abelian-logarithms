import JABTorRoots
import JAATorFubini

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

theorem fwMonicSlicePower (P : Polynomial ℂ) (hm : P.Monic)
    {n : ℕ} (hn : P.natDegree = n + 1)
    (S : Set ℂ) (s : ℂ → ℝ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hframe : ∀ z ∈ S, c * ‖P.eval z‖ ≤ s z) :
    volume {z : ℂ | z ∈ S ∧ s z ≤ t} ≤
      ((n + 1 : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal ((t / c) ^ (2 / ((n + 1 : ℕ) : ℝ))) * (NNReal.pi : ℝ≥0∞)) := by
  have hq := div_nonneg ht hc.le
  have hr := Real.rpow_nonneg hq (((n + 1 : ℕ) : ℝ)⁻¹)
  have hrad : t ≤ c * ((t / c) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (n + 1) := by
    rw [Real.rpow_inv_natCast_pow hq (Nat.succ_ne_zero n), mul_div_cancel₀ _ hc.ne']
  have h := fwMonicPreparedArea P hm hn S s hc hr hrad hframe
  have hs : ((t / c) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (2 : ℕ) =
      (t / c) ^ (2 / ((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_mul_natCast hq]
    congr 1
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  rw [← ENNReal.ofReal_pow hr, hs] at h
  exact h

/-- Integrate the slice estimate without selecting roots across the base. -/
theorem fwMonicBoxPower {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X)
    {V : Set X} {I : Set ℂ} (hv : MeasurableSet V) (hi : MeasurableSet I)
    (s : X × ℂ → ℝ) (hs : Continuous s) (n : ℕ) {c t : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t)
    (hp : ∀ x ∈ V, ∃ P : Polynomial ℂ, P.Monic ∧ P.natDegree = n + 1 ∧
      ∀ z ∈ I, c * ‖P.eval z‖ ≤ s (x, z)) :
    (μ.prod (volume : Measure ℂ)) ((V ×ˢ I) ∩ {p | s p < t}) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal ((t / c) ^ (2 / ((n + 1 : ℕ) : ℝ))) * (NNReal.pi : ℝ≥0∞)) *
        μ V := by
  apply fwBoxSublevel μ volume hv hi s hs t
  intro x hx
  obtain ⟨P, hm, hn, hf⟩ := hp x hx
  refine (measure_mono ?_).trans (fwMonicSlicePower P hm hn I (fun z => s (x,z)) hc ht hf)
  intro z hz
  exact ⟨hz.1, le_of_lt hz.2⟩

end Q484.Local
