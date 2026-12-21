import JTAppSelector

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

/- Appendix B, lines 5101–5105. Each site chooses its local factor
from its own branch. One distinguished site also carries the scalar.
The auxiliary labels are summed before the output entry is read. -/
theorem selector_product_entry25 {V S α E : Type} [Fintype V] [Fintype S]
    [Fintype α] (e : S → V) (edges : Finset E) (src dst : E → V) (root : V)
    (connected : ∀ v, Relation.ReflTransGen
      (fun a b => ∃ k ∈ edges,
        (src k = a ∧ dst k = b) ∨ (src k = b ∧ dst k = a)) root v)
    (s : S) (coeff : α → ℂ) (X : S → Type) (A : ∀ i, α → X i → ℂ)
    (x : ∀ i, X i) :
    (∑ f : V → α,
      (∏ k ∈ edges, if f (src k) = f (dst k) then (1 : ℂ) else 0) *
        (coeff (f (e s)) * ∏ i, A i (f (e i)) (x i))) =
      ∑ a : α, coeff a * ∏ i, A i a (x i) := by
  letI : Nonempty S := ⟨s⟩
  refine Eq.trans ?_ (selector_branch_sum25 e edges src dst root connected
    (fun y => coeff (y s) * ∏ i, A i (y i) (x i)))
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, Function.comp_apply]

end Q484.Crystal.NeroFirstCopy
