import Q484.Spectral.Packing
namespace Q484.Spectral
open Real
private theorem cardExp29 (N : ℕ) (c : ℝ) (h : log (N : ℝ) / log 2 ≤ c) :
    (N : ℝ) ≤ exp (c * log 2) := by
  by_cases hN : N = 0
  · subst N
    simpa using (exp_pos (c * log 2)).le
  have hp : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  exact (log_le_iff_le_exp hp).mp ((div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp h)
theorem actualNodeCards29 (I H : Type) [Fintype I] [Fintype H]
    (A r s : ℕ) (c h : ℝ)
    (hc : log ((r : ℝ) * Fintype.card I) / log 2 ≤ c)
    (hh : log ((packingBound A r s : ℝ) * Fintype.card H) / log 2 ≤ h) :
    (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2) ∧
    (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2) := by
  constructor
  · apply cardExp29
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hc
  · apply cardExp29
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hh
#print axioms actualNodeCards29
end Q484.Spectral
