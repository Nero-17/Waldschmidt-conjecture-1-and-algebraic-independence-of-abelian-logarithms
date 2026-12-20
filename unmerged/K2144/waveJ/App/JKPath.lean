import Mathlib

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

/-- A route from the root using distinct edge labels. Orient the tree away
from the root. Different terminals may share any initial part of a route. -/
inductive EdgeRoute25 {V E : Type} (src dst : E → V) (root : V) :
    V → Finset E → Prop where
  | nil : EdgeRoute25 src dst root root ∅
  | step {e : E} {used : Finset E} :
      EdgeRoute25 src dst root (src e) used → e ∉ used →
      EdgeRoute25 src dst root (dst e) (insert e used)

theorem EdgeRoute25.length_le {V E X : Type} [PseudoMetricSpace X]
    {src dst : E → V} {root target : V} {used : Finset E}
    (route : EdgeRoute25 src dst root target used) (x : V → X) :
    dist (x root) (x target) ≤ ∑ e ∈ used, dist (x (src e)) (x (dst e)) := by
  induction route with
  | nil => simp
  | @step e used _ fresh ih =>
    rw [Finset.sum_insert fresh, add_comm]
    exact (dist_triangle _ (x (src e)) _).trans (add_le_add ih le_rfl)

theorem routed_distance25 {V E S X : Type} [Fintype E] [PseudoMetricSpace X]
    (src dst : E → V) (root : V) (terminal : S → V) (x : V → X)
    (used : S → Finset E)
    (routes : ∀ i, EdgeRoute25 src dst root (terminal i) (used i)) :
    ∀ i, dist (x root) (x (terminal i)) ≤
      ∑ e : E, if e ∈ used i then dist (x (src e)) (x (dst e)) else 0 := by
  intro i
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun e => e ∈ used i) = used i := by
    ext e
    simp
  rw [h]
  exact (routes i).length_le x

end Q484.Crystal.NeroFirstCopy
