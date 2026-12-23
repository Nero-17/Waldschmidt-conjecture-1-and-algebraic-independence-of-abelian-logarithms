import JMapBridgeN6LpCellEnergyCover
import JMapBridgeN6LpCellOscillation
import JMapBridgeN6WeakKernelSampleUniqueness

namespace Q484.PackSeven
open MeasureTheory Filter

/- N6Kodaira, TeX 854. For weak kernel interpolation in n6WeakHarmonicJet
use this injection with the actual Z and S. The chart cover, common radius,
zero-sample representatives and weighted variation estimate must come from
the geometric construction. Point evaluation is only on those representatives.
The matching section and the regularity inputs remain separate obligations. -/
theorem n6CellSampleInjection {X Y U α : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Y] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [Fintype α] {m : ℕ} (μ : Measure X) [IsFiniteMeasure μ]
    (J : U →ₗᵢ[ℝ] Lp ℂ 2 μ) (Z : Submodule ℝ U) (S : U →ₗ[ℝ] (Fin m → ℝ))
    (A : α → Set X) (hA : ∀ i, MeasurableSet (A i))
    (cover : ∀ᵐ x ∂μ, ∃ i, x ∈ A i)
    (z : α → X → Y) (p : α → X) (r b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (strict : r ^ 2 * b < 1)
    (radius : ∀ i, ∀ x ∈ A i, dist (z i x) (z i (p i)) ≤ r)
    (reps : ∀ u ∈ Z, S u = 0 → ∃ (f : X → ℂ) (K : α → ℝ),
      (∀ i, f (p i) = 0) ∧ (f =ᵐ[μ] ⇑(J u)) ∧ (∀ i, 0 ≤ K i) ∧
      (∀ i, ∀ x ∈ A i, ‖f x - f (p i)‖ ≤ K i * dist (z i x) (z i (p i))) ∧
      ∑ i, μ.real (A i) * (K i)^2 ≤ b * ‖u‖^2) :
    ∀ x ∈ Z, ∀ y ∈ Z, S x = S y → x = y := by
  classical
  choose! f K spec using reps
  let F := fun i (u : U) => ∫ x in A i, ‖J u x‖ ^ 2 ∂μ
  let G := fun i (u : U) => μ.real (A i) * (K u i)^2
  have energy := n6LpCellEnergyCover μ J A hA cover
  have cell (u : U) (hu : u ∈ Z) (hs : S u = 0) (i : α) :
      F i u ≤ r ^ 2 * G i u := by
    obtain ⟨zero, same, nonneg, osc, _⟩ := spec u hu hs
    have mem := Lp.memLp (J u)
    have hint : Integrable (fun x => ‖J u x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).mp mem
    exact n6LpCellOscillation (μ := μ) (hA i) (z i) (p i) r (K u i) hr (nonneg i)
      (radius i) (f u) (J u) (osc i) (zero i) (ae_restrict_of_ae same) hint.integrableOn
  exact (n6WeakKernelSampleUniqueness Z S F G (r ^ 2) b (sq_nonneg r) hb strict
    (fun u _ _ => energy u) cell (fun u hu hs => (spec u hu hs).2.2.2.2)).2

#print axioms n6CellSampleInjection
end Q484.PackSeven
