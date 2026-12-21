import JZAppSpan

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem simultaneousTreeSelectors {I U S α : Type} [Fintype I] [Fintype U]
    [Fintype S] [Fintype α] (x : I → U → ℝ × ℝ) (R : I → ℝ) (B : ℝ)
    (h : ∀ i, ∃ L, TreeSpan (x i) Set.univ L ∧ L ≤ R i)
    (hb : (∑ i, R i) ≤ B) (e : I → S → U) (s : I → S) (X : I → S → Type) :
    ∃ edges : I → Finset (U × U),
      (∑ i, ∑ k ∈ edges i, cartesianLength (x i k.1) (x i k.2)) ≤ B ∧
      ∀ i (coeff : α → ℂ) (A : ∀ j, α → X i j → ℂ) (z : ∀ j, X i j),
        (∑ f : U → α,
          (∏ k ∈ edges i, if f k.1 = f k.2 then (1 : ℂ) else 0) *
            (coeff (f (e i (s i))) * ∏ j, A j (f (e i j)) (z j))) =
          ∑ a : α, coeff a * ∏ j, A j a (z j) := by
  choose L htree hle using h
  have hs := fun i : I => treeSpanSelector25 (α := α) (htree i) (e i) (s i) (X i)
  choose edges hcost hselector using hs
  refine ⟨edges, ?_, hselector⟩
  exact (Finset.sum_le_sum fun i _ => (hcost i).le.trans (hle i)).trans hb

end Q484.Crystal.NeroFirstCopy