import JPAppCapacity

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- Appendix B, lines 5095–5106. A sufficient uniform bound by routing
independent coordinates from any planar root, possibly an auxiliary site.
The cardinality constraint is on the actual natural-number product. -/
theorem ordinary_root_edge_capacity25 {S E : Type} [Fintype S] [Fintype E]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (Z : (∀ i, D i) → ℝ) (M : ℝ) (hM : 0 ≤ M) (c : ℝ × ℝ)
    (route : E → Finset S) (length B : E → ℝ)
    (path : ∀ i, cartesianLength c (p i) ≤
      ∑ e, if i ∈ route e then length e else 0)
    (hl : ∀ e, 0 ≤ length e)
    (cap : ∀ e, ((∏ i ∈ route e, Fintype.card (D i) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ B e)
    (budget : (∑ e, length e * B e) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  by_cases h : Nonempty (∀ i, D i)
  · obtain ⟨x⟩ := h
    apply ordinary_root_product_capacity25 p D Z M hM c route length path
    refine tree_log_capacity_budget25 D route length B M ?_ hl ?_ budget
    · intro _ i _
      exact Fintype.card_pos_iff.mpr ⟨x i⟩
    · intro e
      simpa only [Nat.cast_prod] using cap e
  · intro T hT a _ y _
    have zero : (fun i => (Z i : ℂ)) = (0 : (∀ i, D i) → ℂ) := by
      funext i
      exact (h ⟨i⟩).elim
    rw [zero, hT.1.zero S y D, mul_zero]
    exact hM

end Q484.Crystal.NeroFirstCopy
