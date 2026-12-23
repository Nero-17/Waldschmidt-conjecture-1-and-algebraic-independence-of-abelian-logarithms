import Mathlib
namespace Q484.OneEquation
open Filter

theorem u12_common_side_cost (u w : ℕ) (hw : w ≤ u)
    (H B e : ℝ) (hH : 1 ≤ H) (hB : 0 < B)
    (hb : Real.log B ≤ Real.log H + e) :
    Real.log (B ^ w) ≤ (u : ℝ) * Real.log H + (w : ℝ) * e := by
  rw [Real.log_pow]
  have hu : (w : ℝ) ≤ u := by exact_mod_cast hw
  calc
    _ ≤ (w : ℝ) * (Real.log H + e) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hu (Real.log_nonneg hH)) le_rfl

theorem u12_budget (u : ℕ) (ε : ℝ) (hε : 0 < ε) (Amin : ℝ)
    (H y err cost : ℝ → ℕ → ℝ)
    (input : ∀ A : ℝ, Amin < A → 0 < A →
      ∀ᶠ k in atTop, 0 ≤ y A k ∧ A * Real.log (H A k) ≤ y A k ∧
        cost A k ≤ (u : ℝ) * Real.log (H A k) + err A k)
    (small : ∀ A : ℝ, Amin < A → 0 < A → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k in atTop, err A k ≤ δ * y A k) :
    ∃ A : ℝ, Amin < A ∧ 0 < A ∧ ∃ K : ℕ, ∀ k ≥ K, cost A k ≤ ε * y A k := by
  obtain ⟨A,hA⟩ := exists_gt (max (max Amin 0) ((u : ℝ) / (ε / 2)))
  rcases max_lt_iff.mp hA with ⟨hm,hu⟩
  rcases max_lt_iff.mp hm with ⟨hmin,hpos⟩
  have he : 0 < ε / 2 := half_pos hε
  have hratio : (u : ℝ) / A ≤ ε / 2 := by
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hu).le
  refine ⟨A,hmin,hpos,eventually_atTop.1 ?_⟩
  filter_upwards [input A hmin hpos, small A hmin hpos _ he] with k hk he'
  obtain ⟨hy,hH,hc⟩ := hk
  have hh : Real.log (H A k) ≤ y A k / A := (le_div_iff₀ hpos).mpr (by rwa [mul_comm])
  calc
    _ ≤ _ := hc
    _ ≤ (u : ℝ) * (y A k / A) + ε / 2 * y A k :=
      add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) he'
    _ = ((u : ℝ) / A) * y A k + ε / 2 * y A k := by ring
    _ ≤ ε / 2 * y A k + ε / 2 * y A k :=
      add_le_add (mul_le_mul_of_nonneg_right hratio hy) le_rfl
    _ = _ := by ring
end Q484.OneEquation
