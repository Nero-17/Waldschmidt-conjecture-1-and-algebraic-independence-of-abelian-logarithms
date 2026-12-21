import Mathlib

namespace Q484.AddGauss

variable {K σ : Type*} [NormedField K] [IsUltrametricDist K]

theorem jahNSeven_unit_poly (P : MvPolynomial σ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : σ → K, (∀ i, ‖x i‖ ≤ 1) →
      ‖MvPolynomial.eval x P‖ ≤ B := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨max 1 ‖a‖, le_max_left _ _, ?_⟩
    intro x _
    simpa using le_max_right (1 : ℝ) ‖a‖
  | add P Q hP hQ =>
    obtain ⟨B,hB,b⟩ := hP
    obtain ⟨D,_,d⟩ := hQ
    refine ⟨max B D, hB.trans (le_max_left _ _), ?_⟩
    intro x hx
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (b x hx) (d x hx))
  | mul_X P i hP =>
    obtain ⟨B,hB,b⟩ := hP
    refine ⟨B,hB,?_⟩
    intro x hx
    rw [map_mul, MvPolynomial.eval_X, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans (b x hx)

theorem jahNSeven_unit_family {ι : Type*} [Finite ι]
    (P : ι → MvPolynomial σ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j (x : σ → K), (∀ i, ‖x i‖ ≤ 1) →
      ‖MvPolynomial.eval x (P j)‖ ≤ B := by
  classical
  letI := Fintype.ofFinite ι
  choose B hB hb using fun j => jahNSeven_unit_poly (P j)
  have hn (j : ι) : 0 ≤ B j := zero_le_one.trans (hB j)
  refine ⟨max 1 (∑ j, B j), le_max_left _ _, ?_⟩
  intro j x hx
  exact (hb j x hx).trans ((Finset.single_le_sum
    (f := B) (fun i _ => hn i) (Finset.mem_univ j)).trans (le_max_right _ _))

end Q484.AddGauss
