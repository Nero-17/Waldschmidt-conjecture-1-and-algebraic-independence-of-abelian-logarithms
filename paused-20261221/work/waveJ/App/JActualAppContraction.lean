import JResumeAppActualTrees

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem sharedStarContraction {I U S α W : Type} [Fintype I] [Fintype U]
    [DecidableEq U] [Fintype S] [Fintype α] [Fintype W]
    (x : I → U → ℝ × ℝ) (r : I → U) (e : I → S → U) (s : I → S)
    (X : I → S → Type) (port : ∀ i j, W → X i j) :
    ∃ edges : I → Finset (U × U),
      (∑ i, ∑ k ∈ edges i, cartesianLength (x i k.1) (x i k.2)) ≤
        (∑ i, ((Fintype.card U - 1 : ℕ) : ℝ) *
          Finset.univ.sup' ⟨r i, Finset.mem_univ _⟩
            (fun b : U => cartesianLength (x i (r i)) (x i b))) ∧
      ∀ (coeff : I → α → ℂ) (A : ∀ i j, α → X i j → ℂ),
        (∑ w : W, ∏ i, ∑ f : U → α,
          (∏ k ∈ edges i, if f k.1 = f k.2 then (1 : ℂ) else 0) *
            (coeff i (f (e i (s i))) * ∏ j, A i j (f (e i j)) (port i j w))) =
          ∑ w : W, ∏ i, ∑ a : α, coeff i a * ∏ j, A i j a (port i j w) := by
  obtain ⟨edges,hcost,hsel⟩ := actualStarSelectors (α := α) x r e s X
  refine ⟨edges, hcost.trans ?_, ?_⟩
  · refine Finset.sum_le_sum fun i _ => ?_
    let d : U → ℝ := fun b => cartesianLength (x i (r i)) (x i b)
    have hu : (Finset.univ : Finset U).Nonempty := ⟨r i, Finset.mem_univ _⟩
    calc
      _ ≤ ∑ _b ∈ Finset.univ.erase (r i), Finset.univ.sup' hu d :=
        Finset.sum_le_sum fun b _ => Finset.le_sup' d (Finset.mem_univ b)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  · intro coeff A
    refine Finset.sum_congr rfl fun w _ => ?_
    exact Finset.prod_congr rfl fun i _ => hsel i (coeff i) (A i) (fun j => port i j w)

end Q484.Crystal.NeroFirstCopy