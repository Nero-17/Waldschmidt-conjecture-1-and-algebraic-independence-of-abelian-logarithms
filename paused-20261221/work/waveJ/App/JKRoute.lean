import JKPath
import JKTree

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

private def routePoint25 (x : ℝ × ℝ) : ℂ := ⟨x.1, x.2⟩

private theorem routeDist25 (x y : ℝ × ℝ) :
    dist (routePoint25 x) (routePoint25 y) = cartesianLength x y := by
  rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, cartesianLength]
  simp only [Complex.sub_re, Complex.sub_im, routePoint25, pow_two]

/-- Internal vertices may be Steiner points. Each terminal pays only for
the edges on its own route, with its own logarithmic alphabet weight. -/
theorem ordinary_routed_transport25 {V E S : Type} [Fintype S] [Fintype E]
    (src dst : E → V) (terminal : S → V) (x : V → ℝ × ℝ)
    (r : S) (used : S → Finset E)
    (routes : ∀ i, EdgeRoute25 src dst (terminal r) (terminal i) (used i))
    (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (budget : (∑ e : E, ∑ i : S,
      (if e ∈ used i then cartesianLength (x (src e)) (x (dst e)) else 0) *
        (log (Fintype.card (D i)) / log 2)) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (x (terminal i)) (x (terminal j))) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  refine ordinary_tree_transport25 (fun i => x (terminal i)) D Z M hM r
    (fun e i => if e ∈ used i then cartesianLength (x (src e)) (x (dst e)) else 0)
    ?_ budget
  intro i
  simpa only [routeDist25] using
    (routed_distance25 src dst (terminal r) terminal (fun v => routePoint25 (x v))
      used routes i)

end Q484.Crystal.NeroFirstCopy
