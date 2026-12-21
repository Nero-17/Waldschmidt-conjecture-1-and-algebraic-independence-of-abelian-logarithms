import JQTowerJetBudget
namespace Q484.Mixed
open NumberField
open scoped NumberField Classical
theorem towerInfiniteJetBudget {F I S : Type} [Field F] [NumberField F]
    {d J : ℕ} (a : S → I → (Fin d → ℕ) → F)
    (bad' : InfinitePlace F → Finset I) (base slope aa : InfinitePlace F → ℝ)
    (hs : ∀ l, 0 ≤ slope l)
    (hb : ∀ l, base l + (J : ℝ) * slope l ≤ Real.log 2 * aa l)
    (hjet : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (a u i k)‖ ≤ Real.exp (base l + ((∑ j, k j : ℕ) : ℝ) * slope l)) :
    ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (a u i k)‖ ≤ (2 : ℝ) ^ aa l := by
  intro l u i hi k hk
  refine (hjet l u i hi k hk).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_right (show ((∑ j, k j : ℕ) : ℝ) ≤ (J : ℝ) by exact_mod_cast hk) (hs l)
  linarith only [hmul, hb l]
end Q484.Mixed
