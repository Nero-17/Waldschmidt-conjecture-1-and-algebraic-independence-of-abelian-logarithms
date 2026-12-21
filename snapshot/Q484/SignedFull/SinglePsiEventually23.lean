import Q484.SignedFull.DirectPsiRowFieldSize
namespace Q484.HeightGrid
open Filter Q484.Scales Q484.Local Q484.Division Q484.Signed.Direct
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
theorem singlePsiEventually23 {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (D b eF : ℕ) (BF : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ i in atTop, let m := seq i
    let R := smoothR m
    let A := precision α m (Δ i)*R^(b+14)
    let J := ⌈(m:ℝ)*R^20⌉₊
    2 ≤ R ∧ 1 ≤ A ∧ (J:ℝ) ≤ A ∧ (D:ℝ) ≤ R ∧
    ∀ (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F:ℝ)+rootDiscr F ≤ BF*(m:ℝ)^eF → ballThreshold F / Real.log 2 ≤ A := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (D:ℝ)),
    psiRowFieldSize scale eF BF hα.le,
    (scale.R_D ((20:ℕ):ℝ) (show 0 < 2*α by positivity)).def zero_lt_one]
    with i hm hr hd hf h
  intro m R A J
  change 2 ≤ R at hr
  have hr1 : 1 ≤ R := one_le_two.trans hr
  have hm1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hR : R^20 ≤ (Δ i:ℝ)^(2*α) := by
    simpa only [Real.rpow_natCast,one_mul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (smoothR_pos (seq i)).le 20),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (Δ i)) (2*α))] using h
  have h1 : 1 ≤ (m:ℝ)*R^20 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1)
  have h2 : (m:ℝ)*R^20 ≤ precision α m (Δ i) :=
    mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg m)
  have hp := h1.trans h2
  have h3 : precision α m (Δ i)*2 ≤ A :=
    mul_le_mul_of_nonneg_left (hr.trans (le_self_pow₀ hr1 (by omega : b+14 ≠ 0)))
      (zero_le_one.trans hp)
  have h4 : precision α m (Δ i) ≤ A := by linarith only [hp,h3]
  refine ⟨hr,hp.trans h4,?_,hd,fun F _ _ ht => (hf F ht).1.trans h4⟩
  have hc : (J:ℝ) < (m:ℝ)*R^20+1 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
  linarith only [hc,h2,h3,hp]
#print axioms singlePsiEventually23
end Q484.HeightGrid
