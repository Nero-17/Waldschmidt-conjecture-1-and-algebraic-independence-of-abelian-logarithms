import JQTowerJetBudget
namespace Q484.Mixed
open NumberField
open scoped NumberField Classical
theorem finiteJetRegOfClearing {F I S : Type} [Field F] [NumberField F]
    {d J : ℕ} (bad : FinitePlace F → Finset I)
    (a : S → I → (Fin d → ℕ) → F)
    (b : FinitePlace F → ℝ)
    (den : FinitePlace F → I → F)
    (cost : ∀ l i, i ∉ bad l → 1 ≤ l (den l i) * (2 : ℝ) ^ b l)
    (integral : ∀ (l : FinitePlace F) u i, i ∉ bad l →
      ∀ k, (∑ j, k j) ≤ J → l (den l i * a u i k) ≤ 1) :
    ∀ (l : FinitePlace F) u i, i ∉ bad l →
      ∀ k, (∑ j, k j) ≤ J → l (a u i k) ≤ (2 : ℝ) ^ b l := by
  intro l u i hi k hk
  have h := integral l u i hi k hk
  rw [map_mul] at h
  have hc := cost l i hi
  have hd : 0 < l (den l i) := by
    by_contra! hz
    have hn := mul_nonpos_of_nonpos_of_nonneg hz
      (show 0 ≤ (2 : ℝ) ^ b l by positivity)
    linarith
  exact (mul_le_mul_iff_right₀ hd).mp (h.trans hc)
end Q484.Mixed
