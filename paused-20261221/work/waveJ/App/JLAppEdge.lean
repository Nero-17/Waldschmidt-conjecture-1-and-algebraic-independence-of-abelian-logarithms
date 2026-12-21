import JKTree

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- A routed edge carries the product alphabet of its downstream terminals. -/
theorem ordinary_tree_product_capacity25 {S E : Type} [Fintype S] [Fintype E]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (hD : ∀ i, 0 < Fintype.card (D i))
    (Z : (∀ i, D i) → ℝ) (M : ℝ) (hM : 0 ≤ M) (r : S)
    (route : E → Finset S) (length : E → ℝ)
    (path : ∀ i, cartesianLength (p r) (p i) ≤
      ∑ e, if i ∈ route e then length e else 0)
    (budget : (∑ e, length e *
      (log (∏ i ∈ route e, (Fintype.card (D i) : ℝ)) / log 2)) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  apply ordinary_tree_transport25 p D Z M hM r
    (fun e i => if i ∈ route e then length e else 0) path
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) budget
  intro e _
  have nz : ∀ i ∈ route e, (Fintype.card (D i) : ℝ) ≠ 0 := by
    intro i _
    exact_mod_cast (hD i).ne'
  rw [Real.log_prod nz, Finset.sum_div, Finset.mul_sum]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  have eq : Finset.univ.filter (fun i => i ∈ route e) = route e := by
    ext i
    simp
  rw [eq]

end Q484.Crystal.NeroFirstCopy
