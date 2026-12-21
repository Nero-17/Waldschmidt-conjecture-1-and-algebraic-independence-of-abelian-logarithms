import JTAppTree
import JKTree
namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem parent_selector_budget25 {V S α : Type}
    [Fintype V] [DecidableEq V] [Fintype α] [Nonempty S]
    (e : S → V) (parent : V → V) (root : V) (depth : V → ℕ)
    (hd : ∀ v, v ≠ root → depth (parent v) < depth v)
    (x : V → ℝ × ℝ) (L : ℝ)
    (length_le : (∑ k ∈ Finset.univ.erase root,
      cartesianLength (x k) (x (parent k))) ≤ L) :
    (∀ y : S → α,
      (∑ f : V → α, if f ∘ e = y then
        (∏ k ∈ Finset.univ.erase root,
          if f k = f (parent k) then (1 : ℝ) else 0) else 0) =
        if ∀ i j, y i = y j then (1 : ℝ) else 0) ∧
    (∑ k ∈ Finset.univ.erase root,
      cartesianLength (x k) (x (parent k)) *
        (log (Fintype.card α) / log 2)) ≤ L * (log (Fintype.card α) / log 2) := by
  refine ⟨fun y => parent_contraction25 e y parent root depth hd, ?_⟩
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right length_le
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  by_cases h : Fintype.card α = 0
  · simp [h]
  · apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
end Q484.Crystal.NeroFirstCopy
