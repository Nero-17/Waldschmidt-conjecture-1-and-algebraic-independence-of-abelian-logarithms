import Q484.HeightComplex.Taylor
import Q484.Arch.SectionPolynomial
import Q484.Smooth.SimplexMass

namespace Q484.Height
open MvPolynomial Q484.Arch Q484.Smooth
open scoped Classical

variable {σ : Type}

theorem taylorExpPoly_totalDegree (P : MvPolynomial σ ℂ) (M : ℕ) :
    (taylorExpPoly P M).totalDegree ≤ M * P.totalDegree :=
  expPolynomial_totalDegree P M

theorem taylorExpPoly_mass (P : MvPolynomial σ ℂ) (M : ℕ) :
    simplexMass (taylorExpPoly P M) ≤
      ((M : ℝ) + 1) * (max 1 (simplexMass P))^M := by
  unfold taylorExpPoly
  refine (simplexMass_sum _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range M, (max 1 (simplexMass P))^M := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hf : 1 ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hc : simplexMass (C (k.factorial : ℂ)⁻¹ : MvPolynomial σ ℂ) ≤ 1 := by
        refine (simplexMass_C _).trans ?_
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ hf
      refine (simplexMass_mul _ _).trans ?_
      refine (mul_le_of_le_one_right (simplexMass_nonneg _) hc).trans ?_
      refine (simplexMass_pow _ _).trans ?_
      exact (pow_le_pow_left₀ (simplexMass_nonneg P) (le_max_right 1 _) k).trans
        (pow_le_pow_right₀ (le_max_left 1 _) (Finset.mem_range.mp hk).le)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_trans zero_le_one
        (le_max_left _ _)) _)

end Q484.Height
