import JXAppSelector
import JUAppBudget

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

theorem parent_selector_single25 {V S : Type} [Fintype V] [Fintype S]
    (e : S → V) (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v)
    (s : S) (c : ℂ) (X : S → Type) (A : ∀ i, X i → ℂ)
    (x : ∀ i, X i) (β : V → Type)
    [∀ k, Fintype (β k)] [∀ k, Nonempty (β k)] (L : V → ℝ) :
    ((∑ f : V → Unit,
      (∏ k ∈ Finset.univ.erase root, if f k = f (parent k) then (1 : ℂ) else 0) *
        (c * ∏ i, A i (x i))) = c * ∏ i, A i (x i)) ∧
    (∑ k ∈ Finset.univ.erase root, L k * Real.log (Fintype.card (β k × Unit) : ℝ)) =
      ∑ k ∈ Finset.univ.erase root, L k * Real.log (Fintype.card (β k) : ℝ) := by
  simpa using parent_selector_product_cost25 (α := Unit) e parent root depth hd
    s (fun _ => c) X (fun i _ => A i) x β L

/- The step has length at least U⁻⁴. Each vertical projection has
length at most U⁻²⁰. The scale bound by the image tree is spectral. -/
theorem selector_projected_step25 {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N]
    (F : M → N) (hf : ∀ p q, dist (F p) (F q) ≤ dist p q)
    (p q p₀ q₀ : M) {a l U : ℝ} (hU : 2 ≤ U)
    (hl : (U ^ 4)⁻¹ ≤ l) (step : dist p q ≤ l)
    (left : dist p p₀ ≤ (U ^ 20)⁻¹) (right : dist q q₀ ≤ (U ^ 20)⁻¹)
    (tree : a ≤ dist (F p) (F q) + dist (F p) (F p₀) + dist (F q) (F q₀)) :
    a ≤ 2 * l := by
  have hu : 1 ≤ U := by linarith
  have hp : 0 < U := by linarith
  have h16 : 2 ≤ U ^ 16 :=
    hU.trans (by simpa using pow_le_pow_right₀ hu (show 1 ≤ (16 : ℕ) by decide))
  have hη : 2 * (U ^ 20)⁻¹ ≤ (U ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul, ← pow_add] using
      mul_le_mul_of_nonneg_right h16 (show 0 ≤ U ^ 4 by positivity)
  linarith only [tree, hf p q, hf p p₀, hf q q₀, step, left, right, hη, hl]

end Q484.Crystal.NeroFirstCopy
