import Mathlib
namespace Q484.Crystal.NeroFirstCopy
open Real

theorem gamma_step_JS {η γ : ℝ}
    (defn : γ = (sqrt (1 + 4 * η ^ 2) - 1) / 2) (hg : γ ≤ 1) :
    0 ≤ γ ∧ η ^ 2 ≤ 2 * γ := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * η ^ 2)
  have h1 : 1 ≤ sqrt (1 + 4 * η ^ 2) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4 * η ^ 2 from
      le_add_of_nonneg_right (by positivity))
  have hn : 0 ≤ γ := by linarith
  have hroot : sqrt (1 + 4 * η ^ 2) = 2 * γ + 1 := by linarith
  rw [hroot] at hs
  exact ⟨hn, by nlinarith [mul_le_mul_of_nonneg_left hg hn]⟩

theorem gamma_product_JS {η γ t C U : ℝ}
    (defn : γ = (sqrt (1 + 4 * η ^ 2) - 1) / 2) (hg : γ ≤ 1) (ht : 0 ≤ t)
    (bound : 8 * (C + 1) * U ≤ t * η ^ 2) :
    4 * (C + 1) * U ≤ t * γ := by
  linarith only [bound, mul_le_mul_of_nonneg_left (gamma_step_JS defn hg).2 ht]

theorem selector_segment_budget_JS {ι E : Type} [DecidableEq E]
    (s : Finset ι) (edges : Finset E) (segment : ι → Finset E)
    (length : E → ℝ) (ℓ : ι → ℝ)
    (nonneg : ∀ e ∈ edges, 0 ≤ length e)
    (inside : ∀ i ∈ s, segment i ⊆ edges)
    (disjoint : (s : Set ι).PairwiseDisjoint segment)
    (charge : ∀ i ∈ s, ℓ i ≤ ∑ e ∈ segment i, length e) :
    (∑ i ∈ s, ℓ i) ≤ ∑ e ∈ edges, length e := by
  classical
  refine (Finset.sum_le_sum charge).trans ?_
  rw [← Finset.sum_biUnion disjoint]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp he
    exact inside i hi h
  · intro e he _
    exact nonneg e he
end Q484.Crystal.NeroFirstCopy
