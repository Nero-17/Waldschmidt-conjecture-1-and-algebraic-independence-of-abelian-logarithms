import JLAppRoute
import JUAppSelector

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

private def spanAdjacent25 {U : Type} (edges : Finset (U × U)) (a b : U) : Prop :=
  ∃ k ∈ edges, (k.1 = a ∧ k.2 = b) ∨ (k.1 = b ∧ k.2 = a)

private theorem spanEdges25 {U : Type} {x : U → ℝ × ℝ} {V : Set U} {L : ℝ}
    (tree : TreeSpan x V L) :
    ∃ (root : U) (edges : Finset (U × U)),
      (∀ k ∈ edges, k.2 ∈ V) ∧
      (∑ k ∈ edges, cartesianLength (x k.1) (x k.2)) = L ∧
      ∀ v ∈ V, Relation.ReflTransGen (spanAdjacent25 edges) root v := by
  induction tree with
  | root a =>
    refine ⟨a, ∅, by simp, by simp, ?_⟩
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    exact .refl
  | @step V L a b prev ha hb ih =>
    obtain ⟨root, edges, inside, cost, reach⟩ := ih
    have fresh : (a,b) ∉ edges := fun h => hb (inside (a,b) h)
    have lift : ∀ v, Relation.ReflTransGen (spanAdjacent25 edges) root v →
        Relation.ReflTransGen (spanAdjacent25 (insert (a,b) edges)) root v := by
      intro v path
      induction path with
      | refl => exact .refl
      | tail _ step old =>
        obtain ⟨k, hk, h⟩ := step
        exact .tail old ⟨k, Finset.mem_insert_of_mem hk, h⟩
    refine ⟨root, insert (a,b) edges, ?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | old
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (inside k old)
    · rw [Finset.sum_insert fresh, cost, add_comm]
    · intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | old
      · exact .tail (lift a (reach a ha))
          ⟨(a,b), Finset.mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩
      · exact lift v (reach v old)

theorem treeSpanSelector25 {U S α : Type} [Fintype U] [Fintype S] [Fintype α]
    {x : U → ℝ × ℝ} {L : ℝ} (tree : TreeSpan x Set.univ L)
    (e : S → U) (s : S) (X : S → Type) :
    ∃ edges : Finset (U × U),
      (∑ k ∈ edges, cartesianLength (x k.1) (x k.2)) = L ∧
      ∀ (coeff : α → ℂ) (A : ∀ i, α → X i → ℂ) (z : ∀ i, X i),
        (∑ f : U → α,
          (∏ k ∈ edges, if f k.1 = f k.2 then (1 : ℂ) else 0) *
            (coeff (f (e s)) * ∏ i, A i (f (e i)) (z i))) =
          ∑ a : α, coeff a * ∏ i, A i a (z i) := by
  obtain ⟨root, edges, _, cost, reach⟩ := spanEdges25 tree
  refine ⟨edges, cost, ?_⟩
  intro coeff A z
  exact selector_product_entry25 e edges Prod.fst Prod.snd root
    (fun v => reach v (Set.mem_univ v)) s coeff X A z

end Q484.Crystal.NeroFirstCopy
