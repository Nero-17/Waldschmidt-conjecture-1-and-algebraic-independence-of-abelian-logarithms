import Q484.HeightGrid.SeriesBudget
namespace Q484.HeightGrid

theorem n17_refill_budget {K : Type} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {ι : Type} (original truncated residual lift : ι → K)
    (N r rows omitted first second rank : ℕ) (R P gain m ratio C₁ C₂ : ℝ)
    (hN : 0 < N) (hR : 0 < R)
    (size : R^30 ≤ (N : ℝ)^2)
    (bad : omitted * N^2 ≤ (r+2)*rows)
    (hfirst : (first : ℝ)*R^30 ≤ C₁*rows)
    (hsecond : (second : ℝ)*R^30 ≤ C₂*rows)
    (hrank : rank ≤ first + second + omitted)
    (hg : 0 < gain) (hp : 0 ≤ P) (hm : m ≤ P)
    (hr : 0 ≤ ratio) (hsmall : ratio ≤ (2 : ℝ)^(-gain))
    (tail : ∀ i, ‖original i - truncated i‖ ≤
      (2 : ℝ)^m * ratio^(seriesCutOrder gain P + 1))
    (lifted : ∀ i, ‖residual i - lift i‖ ≤ (2 : ℝ)^(-40 * P)) :
    (rank : ℝ)*R^30 ≤ (C₁+C₂+(r:ℝ)+2)*rows ∧
    ∀ i, ‖original i - truncated i + (residual i - lift i)‖ ≤ (2 : ℝ)^(-40 * P) := by
  constructor
  · have hb : (omitted : ℝ) * (N : ℝ)^2 ≤ ((r : ℝ)+2)*rows := by exact_mod_cast bad
    have ho := (mul_le_mul_of_nonneg_left size (Nat.cast_nonneg omitted)).trans hb
    have hk : (rank : ℝ) ≤ (first : ℝ) + second + omitted := by exact_mod_cast hrank
    calc
      _ ≤ ((first : ℝ) + second + omitted)*R^30 :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ _ := by linarith only [hfirst,hsecond,ho]
  · intro i
    exact (ultra _ _).trans (max_le ((tail i).trans
      (seriesCutBudget hg hp hm hr hsmall)) (lifted i))
#print axioms n17_refill_budget
end Q484.HeightGrid
