import Mathlib

namespace Q484.IntegralFirst
open Finset

theorem common_signed_choice {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (n : ℕ) (ε l capacity : ℝ) (he : 0 ≤ ε) (hc : 0 ≤ capacity)
    (error : Ω → ℝ)
    (rms : (∑ ω, error ω ^ 2) ≤ (Fintype.card Ω : ℝ) *
      (capacity * ∑ j ∈ (range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        ε^j * (1+ε)^(n-j) * (n.choose j : ℝ)) ^ 2) :
    ∃ ω, |error ω| ≤ capacity * ((2 : ℝ)^(-l) * (1+3*ε))^n := by
  have tail : (∑ j ∈ (range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        ε^j * (1+ε)^(n-j) * (n.choose j : ℝ)) ≤
        ((2 : ℝ)^(-l) * (1+3*ε))^n := by
    rw [mul_pow, show 1+3*ε = 2*ε+(1+ε) by ring, add_pow, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (g := fun j : ℕ =>
      ((2 : ℝ)^(-l))^n * ((2*ε)^j * (1+ε)^(n-j) * (n.choose j : ℝ))) ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
    intro j hj
    have h := (mem_filter.mp hj).2
    have hfac : 1 ≤ ((2 : ℝ)^(-l))^n * 2^j := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.one_le_rpow (by norm_num) (by linarith)
    calc
      _ ≤ (((2 : ℝ)^(-l))^n * 2^j) * (ε^j * (1+ε)^(n-j) * (n.choose j : ℝ)) :=
        le_mul_of_one_le_left (by positivity) hfac
      _ = _ := by rw [mul_pow (2 : ℝ) ε]; ring
  by_contra! bad
  apply (not_lt_of_ge (rms.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left tail hc) 2)
    (by positivity))))
  simp only [← Finset.card_univ (α := Ω)]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro ω _
  have h := bad ω
  nlinarith [sq_abs (error ω), show 0 ≤ capacity * ((2 : ℝ)^(-l) * (1+3*ε))^n by positivity]

end Q484.IntegralFirst

