import Mathlib

namespace Q484.JAppHetero

variable {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)] [DecidableEq ι] [∀ i, DecidableEq (α i)]

def wordSign (σ : (i : ι) → α i → Bool) (x : (i : ι) → α i) : ℝ :=
  ∏ i, if σ i (x i) then (-1 : ℝ) else 1

private def flip (k : ι) (a : α k) (σ : (i : ι) → α i → Bool) : (i : ι) → α i → Bool :=
  fun i b => if h : i = k then (if (cast (congrArg α h) b) = a then !(σ i b) else σ i b) else σ i b

private theorem flip_twice (k : ι) (a : α k) :
    Function.Involutive (flip k a) := by
  intro σ
  funext i b
  by_cases h : i = k
  · subst i
    by_cases hb : b = a <;> simp [flip, hb]
  · simp [flip, h]

private theorem flip_word (k : ι) (a : α k) (σ : (i : ι) → α i → Bool) (x : (i : ι) → α i) :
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
    (V : β → ((i : ι) → α i) → ℝ) (x y : (i : ι) → α i) (hxy : x ≠ y) :
    (∑ σ : (i : ι) → α i → Bool, ∑ j : β,
      (wordSign σ x * V j x) * (wordSign σ y * V j y)) = 0 := by
  have hd : ∃ k, x k ≠ y k := by
    by_contra! he
    exact hxy (funext he)
  obtain ⟨k, hk⟩ := hd
  let e : Equiv.Perm ((i : ι) → α i → Bool) :=
    ⟨flip k (x k), flip k (x k), flip_twice k (x k), flip_twice k (x k)⟩
  have he := Equiv.sum_comp e (fun σ => ∑ j : β,
    (wordSign σ x * V j x) * (wordSign σ y * V j y))
  have hz : (∑ σ : (i : ι) → α i → Bool, ∑ j : β,
      (wordSign (e σ) x * V j x) * (wordSign (e σ) y * V j y)) =
      -(∑ σ : (i : ι) → α i → Bool, ∑ j : β,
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




variable {β : Type*} [Fintype β]

def permWords (p : (i : ι) → Equiv.Perm (α i)) : Equiv.Perm ((i : ι) → α i) where
  toFun x i := p i (x i)
  invFun x i := (p i).symm (x i)
  left_inv x := by funext i; exact (p i).symm_apply_apply _
  right_inv x := by funext i; exact (p i).apply_symm_apply _

/-- Right composition by the coordinate swaps carries one input to any other. -/
theorem perm_average (f : ((i : ι) → α i) → ℝ) (x y : (i : ι) → α i) :
    (∑ p : (i : ι) → Equiv.Perm (α i), f (permWords p x)) =
      ∑ p : (i : ι) → Equiv.Perm (α i), f (permWords p y) := by
  let t := fun (p : (i : ι) → Equiv.Perm (α i)) (i : ι) =>
    (Equiv.swap (x i) (y i)).trans (p i)
  have ht : Function.Involutive t := by
    intro p
    funext i
    apply Equiv.ext
    intro a
    simp [t]
  let e : Equiv.Perm ((i : ι) → Equiv.Perm (α i)) := ⟨t,t,ht,ht⟩
  have h : ∀ p, permWords (e p) x = permWords p y := by
    intro p
    funext i
    change p i (Equiv.swap (x i) (y i) (x i)) = p i (y i)
    rw [Equiv.swap_apply_left]
  simpa only [h] using (Equiv.sum_comp e (fun p => f (permWords p x))).symm

theorem perm_total (f : ((i : ι) → α i) → ℝ) (x : (i : ι) → α i) :
    (Fintype.card ((i : ι) → α i) : ℝ) * (∑ p : (i : ι) → Equiv.Perm (α i), f (permWords p x)) =
      (Fintype.card ((i : ι) → Equiv.Perm (α i)) : ℝ) * ∑ z, f z := by
  calc
    _ = ∑ _y : (i : ι) → α i, ∑ p : (i : ι) → Equiv.Perm (α i), f (permWords p x) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ y : (i : ι) → α i, ∑ p : (i : ι) → Equiv.Perm (α i), f (permWords p y) :=
      Finset.sum_congr rfl fun y _ => perm_average f x y
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem sign_squared (σ : (i : ι) → α i → Bool) (x : (i : ι) → α i) :
    wordSign σ x * wordSign σ x = 1 := by
  unfold wordSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases h : σ i (x i) <;> simp [h]

/-- Appendix B, expected Gram entry after independent signed permutations on the input legs. -/
theorem expected_gram (V : β → ((i : ι) → α i) → ℝ) (x y : (i : ι) → α i) :
    (∑ p : (i : ι) → Equiv.Perm (α i), ∑ σ : (i : ι) → α i → Bool, ∑ j : β,
      (wordSign σ x * V j (permWords p x)) * (wordSign σ y * V j (permWords p y))) /
       ((Fintype.card ((i : ι) → Equiv.Perm (α i)) : ℝ) * Fintype.card ((i : ι) → α i → Bool)) =
      if x = y then (∑ z, ∑ j, V j z ^ 2) / (Fintype.card ((i : ι) → α i) : ℝ) else 0 := by
  split_ifs with h
  · subst y
    have hs : ∀ (p : (i : ι) → Equiv.Perm (α i)) (σ : (i : ι) → α i → Bool) (j : β),
        (wordSign σ x * V j (permWords p x)) * (wordSign σ x * V j (permWords p x)) =
        V j (permWords p x) ^ 2 := by
      intro p σ j
      rw [mul_mul_mul_comm, sign_squared, one_mul, sq]
    simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    letI : Nonempty ((i : ι) → α i) := ⟨x⟩
    letI : Nonempty ((i : ι) → Equiv.Perm (α i)) := ⟨fun _ => Equiv.refl _⟩
    letI : Nonempty ((i : ι) → α i → Bool) := ⟨fun _ _ => false⟩
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    have hp := perm_total (fun z => ∑ j, V j z ^ 2) x
    calc
      _ = (Fintype.card ((i : ι) → α i → Bool) : ℝ) *
          ((Fintype.card ((i : ι) → α i) : ℝ) * ∑ p : (i : ι) → Equiv.Perm (α i), ∑ j, V j (permWords p x) ^ 2) := by ring
      _ = _ := by rw [hp]; ring
  · have ho : ∀ p : (i : ι) → Equiv.Perm (α i), (∑ σ : (i : ι) → α i → Bool, ∑ j : β,
        (wordSign σ x * V j (permWords p x)) * (wordSign σ y * V j (permWords p y))) = 0 :=
      fun p => off_diagonal_gram (fun j z => V j (permWords p z)) x y h
    simp only [ho, Finset.sum_const_zero, zero_div]

end Q484.JAppHetero


