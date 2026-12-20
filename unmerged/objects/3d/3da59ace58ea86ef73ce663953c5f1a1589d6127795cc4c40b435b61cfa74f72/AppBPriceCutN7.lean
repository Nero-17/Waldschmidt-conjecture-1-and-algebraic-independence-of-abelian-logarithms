import Q484.Unnumbered.AppBPriceSourceN7
namespace Q484.Unnumbered
open Real
theorem appBPriceCutN7 {n E : ℕ} {δ : ℝ} {ι : Type} [Fintype ι]
    (M : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) ι ℝ) (V : Matrix ι (Fin n) ℝ)
    (factor : ∀ x y, M x y = ∑ t, U x t * V t y)
    (budget : (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ ((1 - δ / 2) * (E : ℝ))) :
    M ≠ 0 → 2 * (log (M.rank : ℝ) / log 2) ≤ 2 * (E : ℝ) - δ * E := by
  have h : M = U * V := by ext x y; exact factor x y
  have hr : M.rank ≤ Fintype.card ι := by
    rw [h]
    exact (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
  exact appBPriceSourceN7 (E := E) (δ := δ) M
    ((show (M.rank : ℝ) ≤ Fintype.card ι by exact_mod_cast hr).trans budget)
#print axioms appBPriceCutN7
end Q484.Unnumbered
