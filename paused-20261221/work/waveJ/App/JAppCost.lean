import Q484.Appendix25.Actual

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- Collapse to one terminal and transport each coordinate back along its spoke. -/
theorem ordinary_terminal_star_bound25 {S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (Z : (∀ i, D i) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (r : S) (budget : (∑ i, cartesianLength (p r) (p i) *
      (log (Fintype.card (D i)) / log 2)) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  intro T hT a ha y short
  let V : (∀ i, D i) → ℂ := fun i => (Z i : ℂ)
  change a * T.cost S y D V ≤ M
  by_cases hv : V = 0
  · rw [hv, hT.1.zero S y D, mul_zero]
    exact hM
  have move := hT.1.transport S (fun _ => y r) y D V hv
  rw [hT.1.collapse S (y r) D V hv, zero_add] at move
  refine (mul_le_mul_of_nonneg_left move ha.le).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) budget
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (short r i)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by norm_num)))

end Q484.Crystal.NeroFirstCopy
