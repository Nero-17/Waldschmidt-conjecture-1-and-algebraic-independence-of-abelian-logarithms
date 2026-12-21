import Mathlib

namespace Q484.JAppMiddle

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

def wordSign (σ : ι → α → Bool) (x : ι → α) : ℝ :=
  ∏ i, if σ i (x i) then (-1 : ℝ) else 1

private def flip (k : ι) (a : α) (σ : ι → α → Bool) : ι → α → Bool :=
  fun i b => if i = k ∧ b = a then !(σ i b) else σ i b

private theorem flip_twice (k : ι) (a : α) :
    Function.Involutive (flip k a) := by
  intro σ
  funext i b
  by_cases h : i = k ∧ b = a <;> simp [flip, h]

private theorem flip_word (k : ι) (a : α) (σ : ι → α → Bool) (x : ι → α) :
    wordSign (flip k a σ) x =
      (if x k = a then (-1 : ℝ) else 1) * wordSign σ x := by
  unfold wordSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => if σ i (x i) then (-1 : ℝ) else 1) (Finset.mem_univ k)]
  have he : (∏ i ∈ Finset.univ.erase k, if flip k a σ i (x i) then (-1 : ℝ) else 1) =
      ∏ i ∈ Finset.univ.erase k, if σ i (x i) then (-1 : ℝ) else 1 := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [flip, (Finset.mem_erase.mp hi).1]
  rw [he]
  by_cases h : x k = a
  · subst a
    cases hs : σ k (x k) <;> simp [flip, hs]
  · simp [flip, h]

/-- Appendix B, signed permutations. Conditional on all permutations and
other nodes, the inner product of distinct columns has zero signed sum. -/
theorem off_diagonal_gram {β : Type*} [Fintype β]
    (V : β → (ι → α) → ℝ) (x y : ι → α) (hxy : x ≠ y) :
    (∑ σ : ι → α → Bool, ∑ j : β,
      (wordSign σ x * V j x) * (wordSign σ y * V j y)) = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
  let e : Equiv.Perm (ι → α → Bool) :=
    ⟨flip k (x k), flip k (x k), flip_twice k (x k), flip_twice k (x k)⟩
  have he := Equiv.sum_comp e (fun σ => ∑ j : β,
    (wordSign σ x * V j x) * (wordSign σ y * V j y))
  have hz : (∑ σ : ι → α → Bool, ∑ j : β,
      (wordSign (e σ) x * V j x) * (wordSign (e σ) y * V j y)) =
      -(∑ σ : ι → α → Bool, ∑ j : β,
      (wordSign σ x * V j x) * (wordSign σ y * V j y)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (wordSign (flip k (x k) σ) x * V j x) *
      (wordSign (flip k (x k) σ) y * V j y) = _
    rw [flip_word, flip_word, if_pos rfl, if_neg (Ne.symm hk)]
    ring
  have h := hz.symm.trans he
  linarith only [h]

end Q484.JAppMiddle

