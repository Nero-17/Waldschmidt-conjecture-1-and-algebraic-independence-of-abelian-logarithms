import Mathlib

open MeasureTheory Filter Metric
namespace Q484.PackSeven

variable {g : ℕ}

/- N6Mean, TeX 842–881. Apply at center x and radius κ/M to the correction
and the section in n6MeanFactoredJetOperator. The original chart must supply
τ, its measure comparison and the two pointwise density comparisons. Bound
the two global square roots by V and U+V respectively using the global norms. -/
theorem n6BallEnergyRestrictionMap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : X → ℝ) (hG : Integrable G μ) (hpos : 0 ≤ᵐ[μ] G)
    (c : Fin g → ℂ) (r : ℝ) (M : ℕ) (a : (Fin g → ℂ) → ℝ)
    (F : (Fin g → ℂ) → ℂ) (τ : (Fin g → ℂ) → X) (hτ : Measurable τ)
    (hmap : Measure.map τ (volume.restrict (closedBall c r)) ≤ μ)
    (hbound : ∀ᵐ y ∂volume.restrict (closedBall c r),
      a y ^ (2*M) * ‖F y‖^2 ≤ G (τ y)) :
    Real.sqrt (∫ y in closedBall c r, a y ^ (2*M) * ‖F y‖^2) ≤
      Real.sqrt (∫ x, G x ∂μ) := by
  have hi := hG.mono_measure hmap
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (integral_mono_measure hmap hpos hG)
  rw [integral_map hτ.aemeasurable hi.aestronglyMeasurable]
  refine integral_mono_of_nonneg ?_ (hi.comp_measurable hτ) hbound
  apply Eventually.of_forall
  intro y
  change 0 ≤ a y ^ (2*M) * ‖F y‖^2
  rw [pow_mul]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)

theorem n6BallEnergyRestriction (G : (Fin g → ℂ) → ℝ) (hG : Integrable G volume)
    (hpos : 0 ≤ᵐ[volume] G)
    (c : Fin g → ℂ) (r : ℝ) (M : ℕ) (a : (Fin g → ℂ) → ℝ)
    (F : (Fin g → ℂ) → ℂ)
    (hbound : ∀ᵐ y ∂volume.restrict (closedBall c r),
      a y ^ (2*M) * ‖F y‖^2 ≤ G y) :
    Real.sqrt (∫ y in closedBall c r, a y ^ (2*M) * ‖F y‖^2) ≤
      Real.sqrt (∫ x, G x) := by
  refine n6BallEnergyRestrictionMap volume G hG hpos c r M a F id measurable_id ?_ hbound
  rw [Measure.map_id]
  exact Measure.restrict_le_self

#print axioms n6BallEnergyRestrictionMap
#print axioms n6BallEnergyRestriction
end Q484.PackSeven
