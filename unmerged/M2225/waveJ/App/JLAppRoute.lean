import JKRoute
import Q484.Perimeter.UniformSteiner

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- Truncate a route immediately after a specified used edge. -/
theorem EdgeRoute25.prefix {V E : Type} {src dst : E → V} {root target : V}
    {used : Finset E} (route : EdgeRoute25 src dst root target used)
    (e : E) (he : e ∈ used) :
    ∃ s, EdgeRoute25 src dst root (dst e) s := by
  induction route with
  | nil => simp at he
  | @step f s path fresh ih =>
    rcases Finset.mem_insert.mp he with eq | old
    · subst e
      exact ⟨_, .step path fresh⟩
    · exact ih old

/-- Reachability suffices. Repeated edges can be removed by truncation. -/
theorem route_of_reachable25 {V E : Type} (src dst : E → V) (root target : V)
    (reach : Relation.ReflTransGen (fun a b => ∃ e, src e = a ∧ dst e = b)
      root target) :
    ∃ s, EdgeRoute25 src dst root target s := by
  induction reach with
  | refl => exact ⟨∅, .nil⟩
  | tail _ edge ih =>
    obtain ⟨e, rfl, rfl⟩ := edge
    obtain ⟨s, path⟩ := ih
    by_cases h : e ∈ s
    · exact path.prefix e h
    · exact ⟨_, .step path h⟩

/-- The length bound is shared by all terminals. Reachability does not
require the caller to provide paths or their sets of used edges. -/
theorem reachable_length25 {V E : Type} [Fintype E] (src dst : E → V)
    (root target : V) (x : V → ℝ × ℝ)
    (reach : Relation.ReflTransGen (fun a b => ∃ e, src e = a ∧ dst e = b)
      root target) :
    cartesianLength (x root) (x target) ≤
      ∑ e, cartesianLength (x (src e)) (x (dst e)) := by
  obtain ⟨s, path⟩ := route_of_reachable25 src dst root target reach
  let z : V → ℂ := fun v => ⟨(x v).1, (x v).2⟩
  have hd (u v : V) : dist (z u) (z v) = cartesianLength (x u) (x v) := by
    rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, cartesianLength]
    simp only [Complex.sub_re, Complex.sub_im, z, pow_two]
  have h : dist (z root) (z target) ≤ ∑ e, dist (z (src e)) (z (dst e)) :=
    (path.length_le z).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s) (fun _ _ _ => dist_nonneg))
  simpa only [hd] using h

private def spanComplex25 (x : ℝ × ℝ) : ℂ := ⟨x.1, x.2⟩

private theorem spanDist25 (x y : ℝ × ℝ) :
    dist (spanComplex25 x) (spanComplex25 y) = cartesianLength x y := by
  rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, cartesianLength]
  simp only [Complex.sub_re, Complex.sub_im, spanComplex25, pow_two]

/-- A terminal need not be the root chosen by TreeSpan. -/
theorem tree_span_distance25 {U : Type} {x : U → ℝ × ℝ} {V : Set U} {L : ℝ}
    (tree : TreeSpan x V L) :
    ∀ i ∈ V, ∀ j ∈ V, cartesianLength (x i) (x j) ≤ L := by
  simp only [← spanDist25]
  induction tree with
  | root a =>
    intro i hi j hj
    rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj, dist_self]
  | @step V L a b prev ha _ ih =>
    rw [← spanDist25]
    intro i hi j hj
    rcases Set.mem_insert_iff.mp hi with rfl | hiOld
    · rcases Set.mem_insert_iff.mp hj with rfl | hjOld
      · rw [dist_self]
        exact add_nonneg prev.nonneg dist_nonneg
      · rw [dist_comm]
        exact (dist_triangle _ (spanComplex25 (x a)) _).trans
          (add_le_add (ih _ hjOld _ ha) le_rfl)
    · rcases Set.mem_insert_iff.mp hj with rfl | hjOld
      · exact (dist_triangle _ (spanComplex25 (x a)) _).trans
          (add_le_add (ih _ hiOld _ ha) le_rfl)
      · exact (ih _ hiOld _ hjOld).trans (le_add_of_nonneg_right dist_nonneg)

theorem ordinary_span_transport25 {U S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (Z : (∀ i, D i) → ℝ) (r : S) (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) (L M : ℝ) (tree : TreeSpan x Set.univ L)
    (hM : 0 ≤ M)
    (budget : L * (∑ i, log (Fintype.card (D i)) / log 2) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  refine ordinary_tree_transport25 p D Z M hM r (fun (_ : Unit) (_ : S) => L) ?_ ?_
  · intro i
    simpa only [he, Fintype.sum_unique] using
      tree_span_distance25 tree (e r) (Set.mem_univ _) (e i) (Set.mem_univ _)
  · simpa only [Fintype.sum_unique, Finset.mul_sum] using budget

end Q484.Crystal.NeroFirstCopy
