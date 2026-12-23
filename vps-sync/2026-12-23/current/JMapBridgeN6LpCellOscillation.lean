import Mathlib

open MeasureTheory Filter
namespace Q484.PackSeven

/- N6Kodaira, TeX 854. At the zero-sample estimate for N6WeakHarmonicJet
supply the actual cell A, its coordinates z, sample p, radius and variation
bound. The chart representative f carries the zero value. Identify it
almost everywhere on A with the integrable-square representative g.
For a metric cell in X itself take z = id. -/
theorem n6LpCellOscillation {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (z : X → Y) (p : X) (r K : ℝ) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (radius : ∀ x ∈ A, dist (z x) (z p) ≤ r)
    (f g : X → ℂ)
    (osc : ∀ x ∈ A, ‖f x - f p‖ ≤ K * dist (z x) (z p))
    (zero : f p = 0) (same : f =ᵐ[μ.restrict A] g)
    (hint : IntegrableOn (fun x => ‖g x‖ ^ 2) A μ) :
    (∫ x in A, ‖g x‖ ^ 2 ∂μ) ≤ r ^ 2 * (μ.real A * K ^ 2) := by
  have bound : ∀ᵐ x ∂μ.restrict A, ‖g x‖ ^ 2 ≤ (K * r) ^ 2 := by
    filter_upwards [ae_restrict_mem hA, same] with x hx he
    have h := (osc x hx).trans (mul_le_mul_of_nonneg_left (radius x hx) hK)
    rw [zero, sub_zero, he] at h
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hK hr)]; exact h)
  calc
    _ ≤ ∫ _ in A, (K * r) ^ 2 ∂μ := integral_mono_ae hint (integrable_const _) bound
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring

#print axioms n6LpCellOscillation
end Q484.PackSeven
