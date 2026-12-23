import Mathlib

namespace Q484.Arch
open MeasureTheory Metric

/- N6Mean, TeX 842–881. At the local integral comparison supply the actual
   chart z on U, its measurable inverse extension τ and the original μ.
   Replace hchart by the chart volume identity and hball by the geometric
   inclusion for the selected centre and radius. The inverse law on U
   already suffices for equality after restriction, since the restricted
   volume is a pushforward from U. -/
theorem n6InverseChartMeasure {X : Type*} [MeasurableSpace X] {g : ℕ}
    (μ : Measure X) (U : Set X) (D : Set (Fin g → ℂ))
    (z : X → Fin g → ℂ) (τ : (Fin g → ℂ) → X)
    (hU : MeasurableSet U) (_hD : MeasurableSet D)
    (hz : Measurable z) (hτ : Measurable τ)
    (hchart : (μ.restrict U).map z = volume.restrict D)
    (hinv : ∀ x ∈ U, τ (z x) = x)
    (c : Fin g → ℂ) (r : ℝ) (hball : closedBall c r ⊆ D) :
    (volume.restrict (closedBall c r)).map τ ≤ μ ∧
    ((∀ y ∈ closedBall c r, z (τ y) = y) →
      (∀ y ∈ closedBall c r, τ y ∈ U) →
      (volume.restrict (closedBall c r)).map τ =
        μ.restrict (U ∩ z ⁻¹' closedBall c r)) := by
  have hb : MeasurableSet (closedBall c r) := isClosed_closedBall.measurableSet
  have hset := hU.inter (hz hb)
  have heq : (volume.restrict (closedBall c r)).map τ =
      μ.restrict (U ∩ z ⁻¹' closedBall c r) := by
    rw [← Measure.restrict_restrict_of_subset hball, ← hchart, Measure.restrict_map hz hb,
      Measure.restrict_restrict (hz hb), Set.inter_comm _ U, Measure.map_map hτ hz]
    have hae : τ ∘ z =ᵐ[μ.restrict (U ∩ z ⁻¹' closedBall c r)] id :=
      (ae_restrict_mem hset).mono fun x hx => hinv x hx.1
    rw [Measure.map_congr hae, Measure.map_id]
  exact ⟨heq.le.trans Measure.restrict_le_self, fun _ _ => heq⟩

#print axioms n6InverseChartMeasure
end Q484.Arch
