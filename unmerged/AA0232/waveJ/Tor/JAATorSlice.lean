import JZTorRoots
import JZTorFubini

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

/-- A preparation on each fiber suffices. The roots need no measurable ordering. -/
theorem fwPreparedProductSlice {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ν : Measure ℂ) [SFinite ν]
    (U : Set (X × ℂ)) (hU : MeasurableSet U)
    (sectionNorm : X × ℂ → ℝ) (hs : Measurable sectionNorm)
    (unit : X × ℂ → ℂ) (frame : X × ℂ → ℝ)
    (n : ℕ) {c t r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : t ≤ c * r ^ (n + 1))
    (lower : ∀ p ∈ U, c ≤ frame p * ‖unit p‖)
    (prep : ∀ x : X, ∃ a : Fin (n + 1) → ℂ, ∀ z : ℂ, (x,z) ∈ U →
      sectionNorm (x,z) = frame (x,z) * ‖unit (x,z) * ∏ i, (z - a i)‖)
    (area : ℝ≥0∞) (disk : ∀ z : ℂ, ν (Metric.closedBall z r) ≤ area) :
    (μ.prod ν) {p | p ∈ U ∧ sectionNorm p ≤ t} ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * area * μ Set.univ := by
  apply Q484.JZTorFubini.fiber_bound μ ν
    (hU.inter (measurableSet_le hs measurable_const))
  intro x
  obtain ⟨a, ha⟩ := prep x
  have hcover := fwPreparedSliceRootCover a {z | (x,z) ∈ U}
      (fun z => sectionNorm (x,z)) hc hr ht (by
        intro z hz
        rw [ha z hz, norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (lower (x,z) hz) (norm_nonneg _))
  refine (measure_mono hcover).trans ?_
  refine (measure_iUnion_le (μ := ν) _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : Fin (n + 1), area := Finset.sum_le_sum fun i _ => disk (a i)
    _ = _ := by simp [nsmul_eq_mul]

end Q484.Local
