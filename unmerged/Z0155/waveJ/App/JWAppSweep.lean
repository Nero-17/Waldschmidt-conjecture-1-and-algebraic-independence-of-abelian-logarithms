import JTAppSweep

namespace Q484.JAppHetero

variable {I P S J K : Type} [Fintype P] [Fintype S]
  [Nonempty P] [Nonempty S] [Fintype J] [Fintype K]

/-- Appendix B, lines 5173–5190. Put both families in the same
Frobenius sum before selecting the signed permutation. -/
theorem joint_input_output_sweep (s : Finset I)
    (x : I → P → S → J → ℝ) (y : I → P → S → K → ℝ)
    (A : I → ℝ) (ha : ∀ i ∈ s, 0 < A i)
    (he : ∀ i ∈ s, (∑ p, ∑ u, ((∑ j, x i p u j ^ 2) +
      (∑ k, y i p u k ^ 2))) ≤ A i ^ 2) :
    ∃ p : P, ∃ u : S,
      (∑ j, (∑ i ∈ s, x i p u j)^2) + (∑ k, (∑ i ∈ s, y i p u k)^2) ≤
        (∑ i ∈ s, A i)^2 / ((Fintype.card P : ℝ) * Fintype.card S) := by
  let z : I → P × S × Sum J K → ℝ :=
    fun i r => Sum.elim (x i r.1 r.2.1) (y i r.1 r.2.1) r.2.2
  have hz : ∀ i ∈ s, (∑ r, z i r ^ 2) ≤ A i ^ 2 := by
    intro i hi
    simpa only [z, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr] using he i hi
  obtain ⟨p,u,h⟩ := joint_tail_sample25 s z A ha hz
  refine ⟨p,u,?_⟩
  simpa only [z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h

theorem joint_input_output_entries (s : Finset I)
    (x : I → P → S → J → ℝ) (y : I → P → S → K → ℝ)
    (A : I → ℝ) (ha : ∀ i ∈ s, 0 < A i)
    (he : ∀ i ∈ s, (∑ p, ∑ u, ((∑ j, x i p u j ^ 2) +
      (∑ k, y i p u k ^ 2))) ≤ A i ^ 2) :
    ∃ p : P, ∃ u : S,
      (∀ j, (∑ i ∈ s, x i p u j)^2 ≤
        (∑ i ∈ s, A i)^2 / ((Fintype.card P : ℝ) * Fintype.card S)) ∧
      (∀ k, (∑ i ∈ s, y i p u k)^2 ≤
        (∑ i ∈ s, A i)^2 / ((Fintype.card P : ℝ) * Fintype.card S)) := by
  obtain ⟨p,u,h⟩ := joint_input_output_sweep s x y A ha he
  refine ⟨p,u,?_,?_⟩
  · intro j
    refine le_trans ?_ h
    refine le_trans ?_ (le_add_of_nonneg_right
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    exact Finset.single_le_sum (f := fun l => (∑ i ∈ s, x i p u l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  · intro k
    refine le_trans ?_ h
    refine le_trans ?_ (le_add_of_nonneg_left
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    exact Finset.single_le_sum (f := fun l => (∑ i ∈ s, y i p u l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

end Q484.JAppHetero
