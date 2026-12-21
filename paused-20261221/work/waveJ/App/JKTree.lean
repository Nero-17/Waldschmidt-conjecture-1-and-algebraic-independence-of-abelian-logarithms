import JAppCost

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- Each edge pays once for each coordinate routed through it. -/
theorem routed_edge_budget25 {S E : Type} [Fintype S] [Fintype E]
    (p : S → ℝ × ℝ) (c : ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (charge : E → S → ℝ)
    (path : ∀ i, cartesianLength c (p i) ≤ ∑ e, charge e i) :
    (∑ i, cartesianLength c (p i) * (log (Fintype.card (D i)) / log 2)) ≤
      ∑ e, ∑ i, charge e i * (log (Fintype.card (D i)) / log 2) := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_mul]
  have hlog : 0 ≤ log (Fintype.card (D i)) := by
    by_cases h : Fintype.card (D i) = 0
    · simp [h]
    · apply Real.log_nonneg
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact mul_le_mul_of_nonneg_right (path i)
    (div_nonneg hlog (Real.log_nonneg (by norm_num)))

theorem ordinary_tree_transport25 {S E : Type} [Fintype S] [Fintype E]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (Z : (∀ i, D i) → ℝ) (M : ℝ) (hM : 0 ≤ M) (r : S)
    (charge : E → S → ℝ)
    (path : ∀ i, cartesianLength (p r) (p i) ≤ ∑ e, charge e i)
    (budget : (∑ e, ∑ i, charge e i * (log (Fintype.card (D i)) / log 2)) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  exact ordinary_terminal_star_bound25 p D Z M hM r
    ((routed_edge_budget25 p (p r) D charge path).trans budget)

end Q484.Crystal.NeroFirstCopy
