import JMAppEdge
namespace Q484.Crystal.NeroFirstCopy
open Real
open scoped Classical
theorem tree_log_capacity_budget25 {S E : Type} [Fintype E]
    (D : S → Type) [∀ i, Fintype (D i)]
    (route : E → Finset S) (length B : E → ℝ) (M : ℝ)
    (hD : ∀ e, ∀ i ∈ route e, 0 < Fintype.card (D i))
    (hl : ∀ e, 0 ≤ length e)
    (cap : ∀ e, (∏ i ∈ route e, (Fintype.card (D i) : ℝ)) ≤ (2 : ℝ) ^ B e)
    (budget : (∑ e, length e * B e) ≤ M) :
    (∑ e, length e * (log (∏ i ∈ route e, (Fintype.card (D i) : ℝ)) / log 2)) ≤ M := by
  refine le_trans (Finset.sum_le_sum ?_) budget
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hl e)
  have pos : 0 < ∏ i ∈ route e, (Fintype.card (D i) : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast hD e i hi
  have h := Real.log_le_log pos (cap e)
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr h
end Q484.Crystal.NeroFirstCopy
