import JMapBridgeN6PaperMeanRadius
import JMapBridgeN6MeanActualApproximation

open MeasureTheory Filter Topology Metric Real
open scoped NNReal
namespace Q484.PackSeven
open Q484.Scales Q484.Projection
set_option maxHeartbeats 3000000

/- N6Mean, TeX 856–861. Apply n6PaperMeanApproximation at the original
section estimate. Identify p with the actual cutoff exponent. Supply the
chart z, frame metric a, norm function r and their Lipschitz bounds, the
Kodaira correction v with its integral estimates, and the algebraized s
with its evaluation and chart formulas. Both bounds use this same s.
The corrected sequences below are confined to the proof. -/
theorem n6PaperMeanApproximation {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (d p : ℕ) (hp : 1 ≤ p) (hd : p ≤ d + 1)
    {g : ℕ} (κ : ℝ) (hk : 0 < κ)
    (a r : (Fin g → ℂ) → ℝ) (L T : ℝ≥0)
    (ha : ∀ x, 0 < a x) (hl : LipschitzWith L (fun x => Real.log (a x)))
    (hr : LipschitzWith T r)
    {X S : Type*} (z : X → (Fin g → ℂ)) :
    let R := fun j => smoothR (m j)
    let M := fun j => ⌈(m j : ℝ) * R j ^ (d + 1)⌉₊
    let η := fun j => (R j ^ p)⁻¹
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ∀ (eval : S → X → ℂ) (s : S) (h f cut v : X → ℂ)
      (D V U G A B K : ℝ),
    0 ≤ A → 0 ≤ B → 0 ≤ G → 0 ≤ D → 0 < K →
    D ≤ A * (η j)⁻¹ * (2 * η j) ^ M j * G →
    V ≤ (Real.sqrt (K * M j))⁻¹ * D →
    U ≤ B * G →
    (∀ x, 2 * η j ≤ ‖h x‖ → cut x = 1) →
    (∀ x, eval s x = cut x * f x * h x ^ M j - v x) →
    (∀ x, r (z x) = ‖h x‖) →
    (∀ x, 4 * η j ≤ ‖h x‖ → ∃ F : (Fin g → ℂ) → ℂ, Continuous F ∧
      (∀ y ∈ closedBall (z x) (κ / M j), 2 * η j < r y → DifferentiableAt ℂ F y) ∧
      ‖v x‖ = ‖F (z x)‖ * a (z x) ^ M j ∧
      Real.sqrt (∫ y in closedBall (z x) (κ / M j), a y ^ (2*M j) * ‖F y‖^2) ≤ V) →
    (∀ x, ∃ F : (Fin g → ℂ) → ℂ, Continuous F ∧
      (∀ y ∈ closedBall (z x) (κ / M j), DifferentiableAt ℂ F y) ∧
      ‖eval s x‖ = ‖F (z x)‖ * a (z x) ^ M j ∧
      Real.sqrt (∫ y in closedBall (z x) (κ / M j), a y ^ (2*M j) * ‖F y‖^2) ≤ U + V) →
    (∀ x, 4 * η j ≤ ‖h x‖ →
      ‖eval s x / h x ^ M j - f x‖ ≤
        (C * (Real.sqrt K)⁻¹ * A * (M j : ℝ)^g * (η j)⁻¹ * G) * (1/2 : ℝ)^M j) ∧
    ∀ x, ‖eval s x‖ ≤ C * (M j : ℝ)^g * ((B + (Real.sqrt K)⁻¹ * A * (η j)⁻¹) * G) := by
  intro R M η
  let Mc := fun j => max 1 (M j)
  let ec := fun j => ((max 1 (R j)) ^ p)⁻¹
  obtain ⟨small,_,_,_,hm,he,same,growth,growM⟩ := n6PaperMeanRadius scale d p hp hd
  obtain ⟨C,hC,approx⟩ := n6MeanActualApproximation (S := S) κ hk Mc ec hm he
    growth growM a r L T ha hl hr z
  refine ⟨C,hC,?_⟩
  filter_upwards [small,same,approx] with j hj eq est
  have hM : Mc j = M j := eq.1
  have hη : ec j = η j := eq.2
  rw [hM,hη] at est
  intro eval s h f cut v D V U G A B K
  exact est eval s h f cut v D V U G A B K hj.2.2

#print axioms n6PaperMeanApproximation
end Q484.PackSeven
