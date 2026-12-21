import JAATorRoots

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

/-- Overlap and repeated centers are allowed. -/
theorem fwRootDisksArea {k : ℕ} (a : Fin k → ℂ) (r : ℝ) :
    volume (⋃ i, Metric.closedBall (a i) r) ≤
      (k : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞)) := by
  calc
    _ ≤ ∑' i, volume (Metric.closedBall (a i) r) :=
      measure_iUnion_le (fun i => Metric.closedBall (a i) r)
    _ = _ := by
      rw [tsum_fintype]
      simp only [Complex.volume_closedBall, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]

/-- The slice bound uses no choice of measurable root functions. -/
theorem fwMonicPreparedArea (P : Polynomial ℂ) (hm : P.Monic)
    {n : ℕ} (hn : P.natDegree = n + 1)
    (S : Set ℂ) (s : ℂ → ℝ) {c t r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : t ≤ c * r ^ (n + 1))
    (hframe : ∀ z ∈ S, c * ‖P.eval z‖ ≤ s z) :
    volume {z : ℂ | z ∈ S ∧ s z ≤ t} ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞)) := by
  obtain ⟨a, h⟩ := fwMonicPreparedCover P hm hn S s hc hr ht hframe
  exact (measure_mono h).trans (fwRootDisksArea a r)

end Q484.Local
