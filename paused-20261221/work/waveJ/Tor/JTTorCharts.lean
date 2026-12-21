import Mathlib

open scoped BigOperators

namespace JTTorCharts

theorem sublevel_cover {ι α : Type*} [DecidableEq α]
    (charts : Finset ι) (bad : Finset α) (piece : ι → Finset α)
    (constant : ι → ℝ) (scale : ℝ)
    (cover : ∀ x ∈ bad, ∃ i ∈ charts, x ∈ piece i)
    (estimate : ∀ i ∈ charts, ((piece i).card : ℝ) ≤ constant i * scale) :
    (bad.card : ℝ) ≤ (∑ i ∈ charts, constant i) * scale := by
  have h : bad ⊆ charts.biUnion piece := by
    intro x hx
    exact Finset.mem_biUnion.mpr (cover x hx)
  have hc : bad.card ≤ ∑ i ∈ charts, (piece i).card :=
    (Finset.card_le_card h).trans Finset.card_biUnion_le
  calc
    (bad.card : ℝ) ≤ ∑ i ∈ charts, ((piece i).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ i ∈ charts, constant i * scale := Finset.sum_le_sum estimate
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem sublevel_probability {ι α : Type*} [DecidableEq α]
    (charts : Finset ι) (grid bad : Finset α) (piece : ι → Finset α)
    (constant : ι → ℝ) (decay : ℝ) (hne : grid.Nonempty)
    (cover : ∀ x ∈ bad, ∃ i ∈ charts, x ∈ piece i)
    (estimate : ∀ i ∈ charts,
      ((piece i).card : ℝ) ≤ constant i * decay * grid.card) :
    (bad.card : ℝ) / grid.card ≤ (∑ i ∈ charts, constant i) * decay := by
  have hp : (0 : ℝ) < grid.card := by exact_mod_cast Finset.card_pos.mpr hne
  apply (div_le_iff₀ hp).mpr
  rw [mul_assoc]
  apply sublevel_cover charts bad piece constant _ cover
  intro i hi
  rw [← mul_assoc]
  exact estimate i hi

end JTTorCharts
