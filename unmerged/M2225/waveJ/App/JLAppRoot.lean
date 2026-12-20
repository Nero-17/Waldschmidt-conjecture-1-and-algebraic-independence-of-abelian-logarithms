import JKTree

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- The collapse point is the image of the root under the same scaled
extension that realizes the terminal placement. -/
theorem ordinary_root_transport25 {S E : Type} [Fintype S] [Fintype E]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (Z : (∀ i, D i) → ℝ) (M : ℝ) (hM : 0 ≤ M) (c : ℝ × ℝ)
    (charge : E → S → ℝ)
    (path : ∀ i, cartesianLength c (p i) ≤ ∑ e, charge e i)
    (budget : (∑ e, ∑ i, charge e i * (log (Fintype.card (D i)) / log 2)) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  intro T hT a ha y short
  let V : (∀ i, D i) → ℂ := fun i => (Z i : ℂ)
  change a * T.cost S y D V ≤ M
  by_cases hv : V = 0
  · rw [hv, hT.1.zero S y D, mul_zero]
    exact hM
  obtain ⟨f, agree, contract⟩ := hT.2.extension S p a ha y short
  have spoke : ∀ i, a * T.dist (f c) (y i) ≤ cartesianLength c (p i) := by
    intro i
    have hi : f (p i) = y i := congrFun agree i
    rw [← hi]
    exact contract c (p i)
  have move := hT.1.transport S (fun _ => f c) y D V hv
  rw [hT.1.collapse S (f c) D V hv, zero_add] at move
  refine (mul_le_mul_of_nonneg_left move ha.le).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) ((routed_edge_budget25 p c D charge path).trans budget)
  intro i _
  rw [← mul_assoc]
  have hlog : 0 ≤ log (Fintype.card (D i)) := by
    by_cases h : Fintype.card (D i) = 0
    · simp [h]
    · apply Real.log_nonneg
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact mul_le_mul_of_nonneg_right (spoke i)
    (div_nonneg hlog (Real.log_nonneg (by norm_num)))

end Q484.Crystal.NeroFirstCopy
