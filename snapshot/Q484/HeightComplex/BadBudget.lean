import Q484.HeightComplex.BadJet
import Q484.Scales.LogScale

namespace Q484.Height
open Q484.Smooth Q484.Scales Filter
noncomputable section

def hpDeleted (d N J : ℕ) [NeZero N] (R : ℝ) : ℕ :=
  ⌊(Fintype.card (JetIndex d J × HpGrid d N) : ℝ) / R^40⌋₊

/-- The floor is taken after counting jets. All embeddings receive the
same integer budget even when the actual sets of rows differ. -/
theorem hp_deleted_card {d N J : ℕ} [NeZero N] {R A : ℝ}
    (hr : 1 ≤ R) (ha : A ≤ R^10) (bad : Finset (HpGrid d N))
    (hb : (bad.card : ℝ) ≤ A * (R^50)⁻¹ * Fintype.card (HpGrid d N)) :
    Fintype.card (JetIndex d J) * bad.card ≤ hpDeleted d N J R ∧
    bad.card * ⌊R⌋₊^40 ≤ Fintype.card (HpGrid d N) := by
  have hr' : 0 < R := by linarith
  have hs : (bad.card : ℝ) * R^40 ≤ Fintype.card (HpGrid d N) := by
    calc
      _ ≤ A * (R^50)⁻¹ * Fintype.card (HpGrid d N) * R^40 :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ R^10 * (R^50)⁻¹ * Fintype.card (HpGrid d N) * R^40 := by gcongr
      _ = _ := by field_simp
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul, Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  · have h : (bad.card : ℝ) * (⌊R⌋₊ : ℝ)^40 ≤ Fintype.card (HpGrid d N) := by
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.floor_le hr'.le) 40) (Nat.cast_nonneg _)) hs
    exact_mod_cast h

/-- This is the correction reserve in goodMarkedSampleModel, where d
already includes the four pure coordinates. -/
theorem hp_deleted_reserve (d N J c : ℕ) [NeZero N] {R C : ℝ} (hr : 1 ≤ R)
    (hc : 1 + 2 * ((c+2 : ℕ) : ℝ) ≤ C*R) :
    (hpDeleted d N J R : ℝ) + (Fintype.card (JetIndex d J × HpGrid d N) : ℝ) *
      (2 * ((c+2 : ℕ) : ℝ)) / R^31 ≤
      C*(R^30)⁻¹*Fintype.card (JetIndex d J × HpGrid d N) := by
  have hr' : 0 < R := by linarith
  let n : ℝ := Fintype.card (JetIndex d J × HpGrid d N)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hf : (hpDeleted d N J R : ℝ) ≤ n / R^40 := Nat.floor_le (by positivity)
  have hp : R^31 ≤ R^40 := pow_le_pow_right₀ hr (by decide : 31 ≤ 40)
  calc
    _ ≤ n / R^31 + n * (2 * ((c+2 : ℕ) : ℝ)) / R^31 := by
      exact add_le_add (hf.trans (div_le_div_of_nonneg_left hn (by positivity) hp)) le_rfl
    _ = (1 + 2 * ((c+2 : ℕ) : ℝ)) * n / R^31 := by ring
    _ ≤ (C*R)*n/R^31 := by gcongr
    _ = C*(R^30)⁻¹*n := by field_simp

theorem hp_deleted_eventually (d p c : ℕ) (B C : ℝ) (hC : 0 < C) :
    ∀ᶠ m in atTop, 1 ≤ smoothR m ∧
      18*(d : ℝ) + p*(16*B+1)^2 ≤ (smoothR m)^10 ∧
      1 + 2 * ((c+2 : ℕ) : ℝ) ≤ C*smoothR m := by
  filter_upwards [smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (18*(d : ℝ) + p*(16*B+1)^2)),
    smooth_top.eventually (eventually_ge_atTop ((1 + 2 * ((c+2 : ℕ) : ℝ))/C))]
    with m hr hb hc
  refine ⟨hr,hb.trans ?_,?_⟩
  · simpa only [pow_one] using pow_le_pow_right₀ hr (by decide : 1 ≤ 10)
  · rw [mul_comm C]
    exact (div_le_iff₀ hC).mp hc

end
end Q484.Height
