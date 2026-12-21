import JABTorSlice

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

/-- Local prepared box for lines 866 and 920. The horizontal factor can
also be a singleton. Preparation is used only at points of the base box. -/
theorem fwPreparedClosedBox {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) (B : Set X) (hB : IsClosed B) (z₀ : ℂ) (R : ℝ)
    (s : X × ℂ → ℝ) (hs : Continuous s)
    (unit : X × ℂ → ℂ) (frame : X × ℂ → ℝ)
    (n : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (lower : ∀ p ∈ B ×ˢ Metric.closedBall z₀ R, c ≤ frame p * ‖unit p‖)
    (prep : ∀ x ∈ B, ∃ P : Polynomial ℂ, P.Monic ∧ P.natDegree = n + 1 ∧
      ∀ z ∈ Metric.closedBall z₀ R,
        s (x,z) = frame (x,z) * ‖unit (x,z) * P.eval z‖) :
    ((μ.restrict B).prod (volume : Measure ℂ))
      {p | p ∈ B ×ˢ Metric.closedBall z₀ R ∧ s p < t} ≤
      ((n + 1 : ℕ) : ℝ≥0∞) *
      volume (Metric.closedBall (0 : ℂ) ((t / c) ^ (1 / ((n + 1 : ℕ) : ℝ)))) *
      μ B := by
  have hprep : ∀ x : X, ∃ P : Polynomial ℂ, P.Monic ∧ P.natDegree = n + 1 ∧
      ∀ z : ℂ, (x,z) ∈ B ×ˢ Metric.closedBall z₀ R →
        s (x,z) = frame (x,z) * ‖unit (x,z) * P.eval z‖ := by
    intro x
    by_cases hx : x ∈ B
    · obtain ⟨P, hm, hd, he⟩ := prep x hx
      exact ⟨P, hm, hd, fun z hz => he z hz.2⟩
    · exact ⟨Polynomial.X ^ (n + 1), Polynomial.monic_X_pow _,
        by simp, fun _ hz => (hx hz.1).elim⟩
  have h := fwPreparedMonicVolume (μ.restrict B) (B ×ˢ Metric.closedBall z₀ R)
    (hB.measurableSet.prod Metric.isClosed_closedBall.measurableSet)
    s hs.measurable unit frame n hc ht lower hprep
  rw [Measure.restrict_apply_univ] at h
  refine le_trans (measure_mono ?_) h
  intro p hp
  exact ⟨hp.1, hp.2.le⟩

end Q484.Local
