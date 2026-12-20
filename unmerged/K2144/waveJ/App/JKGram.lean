import JAppMiddle

namespace Q484.JAppMiddle

variable {ι α β : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
  [Fintype β]

def permWords (p : ι → Equiv.Perm α) : Equiv.Perm (ι → α) where
  toFun x i := p i (x i)
  invFun x i := (p i).symm (x i)
  left_inv x := by funext i; exact (p i).symm_apply_apply _
  right_inv x := by funext i; exact (p i).apply_symm_apply _

/-- Right composition by the coordinate swaps carries one input to any other. -/
theorem perm_average (f : (ι → α) → ℝ) (x y : ι → α) :
    (∑ p : ι → Equiv.Perm α, f (permWords p x)) =
      ∑ p : ι → Equiv.Perm α, f (permWords p y) := by
  let t := fun (p : ι → Equiv.Perm α) (i : ι) =>
    (Equiv.swap (x i) (y i)).trans (p i)
  have ht : Function.Involutive t := by
    intro p
    funext i
    apply Equiv.ext
    intro a
    simp [t]
  let e : Equiv.Perm (ι → Equiv.Perm α) := ⟨t,t,ht,ht⟩
  have h : ∀ p, permWords (e p) x = permWords p y := by
    intro p
    funext i
    change p i (Equiv.swap (x i) (y i) (x i)) = p i (y i)
    rw [Equiv.swap_apply_left]
  simpa only [h] using (Equiv.sum_comp e (fun p => f (permWords p x))).symm

theorem perm_total (f : (ι → α) → ℝ) (x : ι → α) :
    (Fintype.card (ι → α) : ℝ) * (∑ p : ι → Equiv.Perm α, f (permWords p x)) =
      (Fintype.card (ι → Equiv.Perm α) : ℝ) * ∑ z, f z := by
  calc
    _ = ∑ _y : ι → α, ∑ p : ι → Equiv.Perm α, f (permWords p x) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ y : ι → α, ∑ p : ι → Equiv.Perm α, f (permWords p y) :=
      Finset.sum_congr rfl fun y _ => perm_average f x y
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem sign_squared (σ : ι → α → Bool) (x : ι → α) :
    wordSign σ x * wordSign σ x = 1 := by
  unfold wordSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases h : σ i (x i) <;> simp [h]

/-- Appendix B, expected Gram entry after independent signed permutations on the input legs. -/
theorem expected_gram (V : β → (ι → α) → ℝ) (x y : ι → α) :
    (∑ p : ι → Equiv.Perm α, ∑ σ : ι → α → Bool, ∑ j : β,
      (wordSign σ x * V j (permWords p x)) * (wordSign σ y * V j (permWords p y))) /
       ((Fintype.card (ι → Equiv.Perm α) : ℝ) * Fintype.card (ι → α → Bool)) =
      if x = y then (∑ z, ∑ j, V j z ^ 2) / (Fintype.card (ι → α) : ℝ) else 0 := by
  split_ifs with h
  · subst y
    have hs : ∀ (p : ι → Equiv.Perm α) (σ : ι → α → Bool) (j : β),
        (wordSign σ x * V j (permWords p x)) * (wordSign σ x * V j (permWords p x)) =
        V j (permWords p x) ^ 2 := by
      intro p σ j
      rw [mul_mul_mul_comm, sign_squared, one_mul, sq]
    simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    letI : Nonempty (ι → α) := ⟨x⟩
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    have hp := perm_total (fun z => ∑ j, V j z ^ 2) x
    calc
      _ = (Fintype.card (ι → α → Bool) : ℝ) *
          ((Fintype.card (ι → α) : ℝ) * ∑ p : ι → Equiv.Perm α, ∑ j, V j (permWords p x) ^ 2) := by ring
      _ = _ := by rw [hp]; ring
  · have ho : ∀ p : ι → Equiv.Perm α, (∑ σ : ι → α → Bool, ∑ j : β,
        (wordSign σ x * V j (permWords p x)) * (wordSign σ y * V j (permWords p y))) = 0 :=
      fun p => off_diagonal_gram (fun j z => V j (permWords p z)) x y h
    simp only [ho, Finset.sum_const_zero, zero_div]

end Q484.JAppMiddle
