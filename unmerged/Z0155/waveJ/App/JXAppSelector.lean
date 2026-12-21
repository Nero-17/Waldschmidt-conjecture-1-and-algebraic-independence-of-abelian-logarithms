import JWAppSelector
namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

theorem parent_selector_product_cost25 {V S α : Type}
    [Fintype V] [Fintype S] [Fintype α] [Nonempty α]
    (e : S → V) (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v)
    (s : S) (coeff : α → ℂ) (X : S → Type) (A : ∀ i, α → X i → ℂ)
    (x : ∀ i, X i) (β : V → Type)
    [∀ k, Fintype (β k)] [∀ k, Nonempty (β k)] (L : V → ℝ) :
    ((∑ f : V → α,
      (∏ k ∈ Finset.univ.erase root, if f k = f (parent k) then (1 : ℂ) else 0) *
        (coeff (f (e s)) * ∏ i, A i (f (e i)) (x i))) =
      ∑ a : α, coeff a * ∏ i, A i a (x i)) ∧
    (∑ k ∈ Finset.univ.erase root, L k * Real.log (Fintype.card (β k × α) : ℝ)) =
      (∑ k ∈ Finset.univ.erase root, L k * Real.log (Fintype.card (β k) : ℝ)) +
      (∑ k ∈ Finset.univ.erase root, L k) * Real.log (Fintype.card α : ℝ) := by
  exact ⟨parent_selector_product25 e parent root depth hd s coeff X A x,
    selector_all_edges_cost25 (Finset.univ.erase root) β α L⟩
end Q484.Crystal.NeroFirstCopy
