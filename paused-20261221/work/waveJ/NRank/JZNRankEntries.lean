import Mathlib
namespace Q484.JUNRankSum
abbrev layerEntries (s d : ℕ) :=
  Fin (2 ^ s) × Fin (2 ^ s) × Fin (2 ^ s) × Fin d × Fin d
theorem card_layerEntries (s d : ℕ) :
    Fintype.card (layerEntries s d) = 2 ^ (3 * s) * d ^ 2 := by
  simp only [layerEntries, Fintype.card_prod, Fintype.card_fin]
  rw [Nat.mul_comm 3 s, pow_mul]
  ring
theorem layer_frobenius (s d : ℕ) (x : layerEntries s d → ℂ)
    (B : ℝ) (hx : ∀ i, ‖x i‖ ≤ B) :
    Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤
      Real.sqrt ((2 : ℝ) ^ (3 * s) * (d : ℝ) ^ 2 * B ^ 2) := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : layerEntries s d, B ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_layerEntries]
      push_cast <;> rfl
theorem layer_log_cost (s d : ℕ) (x : layerEntries s d → ℂ)
    (B : ℝ) (hx : ∀ i, ‖x i‖ ≤ B) :
    Real.log (2 + Real.sqrt (∑ i, ‖x i‖ ^ 2)) ≤
      Real.log (2 + Real.sqrt ((2 : ℝ) ^ (3 * s) * (d : ℝ) ^ 2 * B ^ 2)) :=
  Real.log_le_log (by positivity) (add_le_add le_rfl (layer_frobenius s d x B hx))
end Q484.JUNRankSum
