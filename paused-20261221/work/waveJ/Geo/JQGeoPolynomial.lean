import Q484.Main.Corpet
namespace Q484.Main
variable {L σ ι : Type*} [NormedField L]

theorem graph_polynomial_bound (P : MvPolynomial σ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → L, (∀ k, ‖x k‖ ≤ 1) →
      ‖MvPolynomial.eval x P‖ ≤ C := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖, norm_nonneg _, ?_⟩
    intro x _
    simp
  | add P Q hP hQ =>
    obtain ⟨C, hc, hp⟩ := hP
    obtain ⟨D, hd, hq⟩ := hQ
    refine ⟨C + D, add_nonneg hc hd, ?_⟩
    intro x hx
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hp x hx) (hq x hx))
  | mul_X P i hP =>
    obtain ⟨C, hc, hp⟩ := hP
    refine ⟨C, hc, ?_⟩
    intro x hx
    rw [map_mul, MvPolynomial.eval_X, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans (hp x hx)

theorem graph_polynomial_family_bound
    (s : Finset ι) (P : ι → MvPolynomial σ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ s, ∀ x : σ → L,
      (∀ k, ‖x k‖ ≤ 1) → ‖MvPolynomial.eval x (P i)‖ ≤ C := by
  choose C hc h using fun i => graph_polynomial_bound (P i)
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro i hi x hx
  exact (h i x hx).trans (Finset.single_le_sum (f := C) (fun j _ => hc j) hi)
end Q484.Main
