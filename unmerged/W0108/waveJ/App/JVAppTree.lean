import JUAppTree
import JUAppSelector
namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

theorem parent_selector_product25 {V S α : Type}
    [Fintype V] [DecidableEq V] [Fintype S] [Fintype α]
    (e : S → V) (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v)
    (s : S) (coeff : α → ℂ) (X : S → Type) (A : ∀ i, α → X i → ℂ)
    (x : ∀ i, X i) :
    (∑ f : V → α,
      (∏ k ∈ Finset.univ.erase root, if f k = f (parent k) then (1 : ℂ) else 0) *
        (coeff (f (e s)) * ∏ i, A i (f (e i)) (x i))) =
      ∑ a : α, coeff a * ∏ i, A i a (x i) := by
  exact selector_product_entry25 e (Finset.univ.erase root) id parent root
    (parentEdgesReachable parent root depth hd) s coeff X A x
end Q484.Crystal.NeroFirstCopy
