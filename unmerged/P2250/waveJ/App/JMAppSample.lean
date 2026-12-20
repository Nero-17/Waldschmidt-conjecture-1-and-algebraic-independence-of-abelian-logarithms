import JLAppGram

namespace Q484.JAppHetero

/-- One pair is selected for the entire cost, including all summands. -/
theorem select_joint_sample {P S : Type*} [Fintype P] [Fintype S]
    [Nonempty P] [Nonempty S] (cost : P → S → ℝ) (bound : ℝ)
    (h : (∑ p, ∑ s, cost p s) / ((Fintype.card P : ℝ) * Fintype.card S) ≤ bound) :
    ∃ p s, cost p s ≤ bound := by
  by_contra! hf
  have ha : (∑ _p : P, ∑ _s : S, bound) < ∑ p, ∑ s, cost p s := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro p _
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro s _
    exact hf p s
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ha
  have hb := (div_le_iff₀ (by positivity : 0 < (Fintype.card P : ℝ) * Fintype.card S)).mp h
  apply (not_lt_of_ge hb)
  convert ha using 1 <;> ring

/-- Apply the sample selection to the entire discarded tensor after
summing its error patterns using the same randomness. -/
theorem select_discarded_tensor {P S J : Type*} [Fintype P] [Fintype S]
    [Nonempty P] [Nonempty S] [Fintype J] (tail : P → S → J → ℝ)
    (bound : ℝ) (h : (∑ p, ∑ s, ∑ j, (tail p s j) ^ 2) /
      ((Fintype.card P : ℝ) * Fintype.card S) ≤ bound ^ 2) :
    ∃ p s, (∑ j, (tail p s j) ^ 2) ≤ bound ^ 2 ∧ ∀ j, |tail p s j| ≤ |bound| := by
  obtain ⟨p, s, hs⟩ := select_joint_sample (fun p s => ∑ j, (tail p s j) ^ 2) _ h
  refine ⟨p, s, hs, fun j => ?_⟩
  have hj : (tail p s j) ^ 2 ≤ bound ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun k => (tail p s k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)) hs
  exact sq_le_sq.mp hj

variable {ι β γ : Type*} {α : ι → Type*}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [Fintype β] [Fintype γ]

theorem contraction_good_sample
    (V : β → ((i : ι) → α i) → ℝ) (U : γ → ((i : ι) → α i) → ℝ) :
    ∃ (p : (i : ι) → Equiv.Perm (α i)) (σ : (i : ι) → α i → Bool),
      (∑ j : β, ∑ k : γ, (∑ x, (wordSign σ x * V j (permWords p x)) * U k x) ^ 2) ≤
      ((∑ z, ∑ j, V j z ^ 2) / (Fintype.card ((i : ι) → α i) : ℝ)) *
        ∑ k, ∑ x, U k x ^ 2 := by
  letI : Nonempty ((i : ι) → Equiv.Perm (α i)) := ⟨fun _ => Equiv.refl _⟩
  letI : Nonempty ((i : ι) → α i → Bool) := ⟨fun _ _ => false⟩
  exact select_joint_sample
    (fun p σ => ∑ j : β, ∑ k : γ, (∑ x, (wordSign σ x * V j (permWords p x)) * U k x) ^ 2)
    _ (expected_contraction_energy V U).le

end Q484.JAppHetero
