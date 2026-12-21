import JVAppTree
namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

theorem selector_edge_delta25 {β α : Type} (b c : β) (a d : α) :
    (if (b, a) = (c, d) then (1 : ℂ) else 0) =
      (if b = c then (1 : ℂ) else 0) * (if a = d then (1 : ℂ) else 0) := by
  by_cases h : b = c <;> simp [h]

theorem selector_edge_contract25 {β α : Type} [Fintype β] [Fintype α]
    (b : β) (a : α) (w : β → α → ℂ) :
    (∑ c : β, ∑ d : α,
      (if (b, a) = (c, d) then (1 : ℂ) else 0) * w c d) = w b a := by
  simp only [selector_edge_delta25, mul_assoc]
  simp [ite_mul]

theorem selector_all_edges_cost25 {E : Type} (edges : Finset E)
    (β : E → Type) [∀ k, Fintype (β k)] [∀ k, Nonempty (β k)]
    (α : Type) [Fintype α] [Nonempty α] (L : E → ℝ) :
    (∑ k ∈ edges, L k * Real.log (Fintype.card (β k × α) : ℝ)) =
      (∑ k ∈ edges, L k * Real.log (Fintype.card (β k) : ℝ)) +
      (∑ k ∈ edges, L k) * Real.log (Fintype.card α : ℝ) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), mul_add]
end Q484.Crystal.NeroFirstCopy
