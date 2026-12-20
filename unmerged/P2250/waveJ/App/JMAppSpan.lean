import JLAppRoot
import JLAppRoute

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem ordinary_steiner_root_span25 {U S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (Z : (∀ i, D i) → ℝ) (r : U) (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) (L M : ℝ) (tree : TreeSpan x Set.univ L)
    (hM : 0 ≤ M)
    (budget : L * (∑ i, log (Fintype.card (D i)) / log 2) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  refine ordinary_root_transport25 p D Z M hM (x r) (fun (_ : Unit) (_ : S) => L) ?_ ?_
  · intro i
    simpa only [he i, Fintype.sum_unique] using
      tree_span_distance25 tree r (Set.mem_univ _) (e i) (Set.mem_univ _)
  · simpa only [Fintype.sum_unique, Finset.mul_sum] using budget

end Q484.Crystal.NeroFirstCopy
