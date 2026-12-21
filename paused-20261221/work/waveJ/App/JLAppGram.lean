import JKHetero

namespace Q484.JAppHetero

private theorem node_sum_swap {P S B X : Type*}
    [Fintype P] [Fintype S] [Fintype B] [Fintype X] (f : P → S → B → X → ℝ) :
    (∑ p, ∑ s, ∑ j, ∑ x, f p s j x) =
      ∑ x, ∑ p, ∑ s, ∑ j, f p s j x := by
  calc
    _ = ∑ p, ∑ s, ∑ x, ∑ j, f p s j x := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = ∑ p, ∑ x, ∑ s, ∑ j, f p s j x := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

private theorem node_energy {P S B X : Type*}
    [Fintype P] [Fintype S] [Fintype B] [Fintype X] [DecidableEq X]
    (A : P → S → B → X → ℝ) (d c : ℝ)
    (hg : ∀ x y, (∑ p, ∑ s, ∑ j, A p s j x * A p s j y) / d =
      if x = y then c else 0) (u : X → ℝ) :
    (∑ p, ∑ s, ∑ j, (∑ x, A p s j x * u x) ^ 2) / d = c * ∑ x, u x ^ 2 := by
  have hex : ∀ p s j, (∑ x, A p s j x * u x) ^ 2 =
      ∑ x, ∑ y, (A p s j x * A p s j y) * (u x * u y) := by
    intro p s j
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp only [hex]
  rw [node_sum_swap, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [node_sum_swap, Finset.sum_div]
  calc
    _ = ∑ y, (if x = y then c else 0) * (u x * u y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← hg, div_mul_eq_mul_div]
      simp only [Finset.sum_mul]
    _ = _ := by simp [ite_mul, sq]

variable {ι β γ : Type*} {α : ι → Type*}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [Fintype β] [Fintype γ]

/-- For a fixed upstream tensor U, contract the input legs of the next
node V. The untouched legs index the columns k. Only this node's fresh
signs and permutations are averaged. -/
theorem expected_contraction_energy
    (V : β → ((i : ι) → α i) → ℝ) (U : γ → ((i : ι) → α i) → ℝ) :
    (∑ p : (i : ι) → Equiv.Perm (α i), ∑ σ : (i : ι) → α i → Bool,
      ∑ j : β, ∑ k : γ, (∑ x, (wordSign σ x * V j (permWords p x)) * U k x) ^ 2) /
      ((Fintype.card ((i : ι) → Equiv.Perm (α i)) : ℝ) * Fintype.card ((i : ι) → α i → Bool)) =
    ((∑ z, ∑ j, V j z ^ 2) / (Fintype.card ((i : ι) → α i) : ℝ)) *
      ∑ k, ∑ x, U k x ^ 2 := by
  rw [node_sum_swap, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact node_energy (fun p σ j x => wordSign σ x * V j (permWords p x))
    _ _ (expected_gram V) (U k)

end Q484.JAppHetero
