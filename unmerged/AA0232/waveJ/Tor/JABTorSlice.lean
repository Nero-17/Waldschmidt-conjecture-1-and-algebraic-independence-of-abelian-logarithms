import JAATorSlice
import JAATorRoots

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

/-- No enumeration of the roots is required as input. This form uses the
actual complex disk volume, with the horizontal measure restricted to a box. -/
theorem fwPreparedMonicVolume {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : Set (X × ℂ)) (hU : MeasurableSet U)
    (s : X × ℂ → ℝ) (hs : Measurable s)
    (unit : X × ℂ → ℂ) (frame : X × ℂ → ℝ)
    (n : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (lower : ∀ p ∈ U, c ≤ frame p * ‖unit p‖)
    (prep : ∀ x : X, ∃ P : Polynomial ℂ, P.Monic ∧ P.natDegree = n + 1 ∧
      ∀ z : ℂ, (x,z) ∈ U → s (x,z) = frame (x,z) * ‖unit (x,z) * P.eval z‖) :
    (μ.prod (volume : Measure ℂ)) {p | p ∈ U ∧ s p ≤ t} ≤
      ((n + 1 : ℕ) : ℝ≥0∞) *
      volume (Metric.closedBall (0 : ℂ) ((t / c) ^ (1 / ((n + 1 : ℕ) : ℝ)))) *
      μ Set.univ := by
  have hk : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hr : 0 ≤ (t / c) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by positivity
  have hp : t ≤ c * ((t / c) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ht hc.le), one_div,
      inv_mul_cancel₀ hk, Real.rpow_one, mul_comm c, div_mul_cancel₀ _ hc.ne']
  refine fwPreparedProductSlice μ volume U hU s hs unit frame n hc hr hp lower ?_ _ ?_
  · intro x
    obtain ⟨P, hm, hd, he⟩ := prep x
    obtain ⟨a, ha⟩ := fwMonicComplexFactors P hm hd
    refine ⟨a, fun z hz => ?_⟩
    rw [he z hz, ha z]
  · intro z
    rw [Complex.volume_closedBall, Complex.volume_closedBall]

end Q484.Local

