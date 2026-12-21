import JLTreeMean
namespace Q484.IntegralFirst
open Finset
theorem coordinate_energy {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ]
    (V : κ → ι → ℝ) (x : ι → ℝ) (v : κ → ℝ) (u : ℝ)
    (hv : ∀ r i, |V r i| ≤ v r) (hu : ∀ i, |x i| ≤ u) :
    ((∑ r, ∑ i, V r i ^ 2) * (∑ i, x i ^ 2)) / (Fintype.card ι : ℝ) ≤
      (∑ r, v r ^ 2) * ((Fintype.card ι : ℝ) * u ^ 2) := by
  have bound (f : ι → ℝ) (c : ℝ) (h : ∀ i, |f i| ≤ c) :
      ∑ i, f i ^ 2 ≤ (Fintype.card ι : ℝ) * c ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, c ^ 2 := sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f i)) (h i) 2
      _ = _ := by simp
  have mat : (∑ r, ∑ i, V r i ^ 2) ≤
      (Fintype.card ι : ℝ) * ∑ r, v r ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun r _ => bound (V r) (v r) (hv r)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card ι)).mpr
  exact (mul_le_mul mat (bound x u hu) (by positivity) (by positivity)).trans_eq
    (by ring)

theorem shared_node_budget {α : Type} (nodes : Finset α)
    (energy : α → ℝ) (d t : ℝ) (ht : 0 ≤ t)
    (h : ∀ a ∈ nodes, (nodes.card : ℝ) ^ 2 * energy a ≤ d * t ^ 2) :
    ∃ b : α → ℝ, (∀ a ∈ nodes, 0 ≤ b a) ∧
      (∀ a ∈ nodes, energy a ≤ d * b a ^ 2) ∧
      (∑ a ∈ nodes, b a) ≤ t := by
  refine ⟨fun _ => t / nodes.card, fun _ _ => by positivity, ?_, ?_⟩
  · intro a ha
    have hc : 0 < (nodes.card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨a, ha⟩
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact h a ha)
  · rw [sum_const, nsmul_eq_mul]
    by_cases hc : nodes.card = 0
    · simpa [hc] using ht
    · exact le_of_eq (mul_div_cancel₀ t
        (by exact_mod_cast hc : (nodes.card : ℝ) ≠ 0))
end Q484.IntegralFirst
