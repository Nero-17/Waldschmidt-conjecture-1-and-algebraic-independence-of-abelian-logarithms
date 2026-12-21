import Q484.Scales.Paper

namespace Q484.SingleCrystal
open Q484.Scales Filter

theorem streamSharedCut {m Δ : ℕ → ℕ} (paper : PaperScale m Δ)
    {α c : ℝ} (ha : 0 ≤ α) (hc : 0 ≤ c) (E : ℕ)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L) :
    ∀ᶠ i in atTop,
    let P := precision α (m i) (Δ i)
    let R := smoothR (m i)
    let H := ⌈P * R^(c+1)⌉₊
    ∀ (D J : ℕ) (M : ℝ), (D:ℝ) ≤ P * R^c → (J:ℝ) ≤ P * R^c →
      Real.logb 2 (max 1 M) ≤ P * R^c →
      W * (E * (D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)) ≤ H*L := by
  filter_upwards [paper.m_top.eventually (eventually_ge_atTop 1),
    paper.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp paper.m_top).eventually
      (eventually_ge_atTop ((3*W*(E:ℝ)+41)/L))] with i hm hΔ hR₁ hconst
  intro P R H D J M hd hj hm'
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ m i by exact_mod_cast hm)
    (Real.one_le_rpow (show (1:ℝ) ≤ Δ i by exact_mod_cast hΔ) (by positivity))
  have hR : 1 ≤ R := hR₁
  have hp : P ≤ P * R^c :=
    le_mul_of_one_le_right (zero_le_one.trans hP) (Real.one_le_rpow hR hc)
  have hb : (D:ℝ) + J + 1 ≤ 3*(P * R^c) := by linarith only [hd,hj,hP,hp]
  have ht : 3*W*(E:ℝ)+41 ≤ R*L := (div_le_iff₀ hL).mp hconst
  refine le_trans (b := P * R^(c+1) * L) ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le)
  rw [Real.rpow_add_one (show R ≠ 0 from (zero_lt_one.trans_le hR).ne')]
  push_cast
  linarith only [hp,hm',mul_le_mul_of_nonneg_left hb (show 0 ≤ W*(E:ℝ) by positivity),
    mul_le_mul_of_nonneg_right ht ((zero_le_one.trans hP).trans hp)]

theorem streamSharedCutFamily {m Δ : ℕ → ℕ} (paper : PaperScale m Δ)
    {α c : ℝ} (ha : 0 ≤ α) (hc : 0 ≤ c) {V : Type*} [Finite V]
    (E : V → ℕ) {W L : V → ℝ} (hW : ∀ v, 0 ≤ W v) (hL : ∀ v, 0 < L v) :
    ∀ᶠ i in atTop, ∀ v,
    let P := precision α (m i) (Δ i)
    let R := smoothR (m i)
    let H := ⌈P * R^(c+1)⌉₊
    ∀ (D J : ℕ) (M : ℝ), (D:ℝ) ≤ P * R^c → (J:ℝ) ≤ P * R^c →
      Real.logb 2 (max 1 M) ≤ P * R^c →
      W v * (E v * (D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)) ≤ H*L v :=
  eventually_all.mpr fun v => streamSharedCut paper ha hc (E v) (hW v) (hL v)

#print axioms streamSharedCut
#print axioms streamSharedCutFamily
end Q484.SingleCrystal
