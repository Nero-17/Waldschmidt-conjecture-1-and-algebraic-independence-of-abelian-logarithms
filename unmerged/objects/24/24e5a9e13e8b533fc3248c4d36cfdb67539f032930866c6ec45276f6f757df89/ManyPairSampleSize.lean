import Q484.JointCrystal.ManyPairChartEventually
namespace Q484.JointCrystal
open Q484.Scales Filter
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem manyPairSampleSize (n d cc : ℕ) (hn : 1 ≤ n) (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))],
      cc ≤ ⌈smoothR m^31⌉₊^2 ∧
      3 * (⌈smoothR m^31⌉₊^2 * ⌈smoothR m^31⌉₊^2) < Fintype.card (Fin d → ZMod (m^(2*n))) := by
  have ho := exp_little (F := smoothR) (G := fun m => (m:ℝ))
    (Eventually.of_forall smoothR_pos) tendsto_natCast_atTop_atTop smooth_log_nat
    ((129:ℕ):ℝ) zero_lt_one
  filter_upwards [ho.def zero_lt_one, smooth_top.eventually (eventually_ge_atTop 4),
    smooth_top.eventually (eventually_ge_atTop (cc:ℝ))] with m hj hr hc
  intro inst
  have h : 1 ≤ smoothR m := by linarith
  have hs : smoothR m^129 ≤ (m : ℝ) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ smoothR m^129),
      Nat.abs_cast, one_mul] using hj
  constructor
  · have : (cc : ℝ) ≤ (⌈smoothR m^31⌉₊ : ℝ) := hc.trans
      ((le_self_pow₀ h (by decide : 31 ≠ 0)).trans (Nat.le_ceil _))
    exact (Nat.cast_le.mp this).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  refine lt_of_lt_of_le ?_ ((Nat.le_self_pow (by omega : 2*n ≠ 0) m).trans (Nat.le_self_pow hd.ne' _))
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  have hb : (⌈smoothR m^31⌉₊ : ℝ) ≤ smoothR m^32 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ smoothR m^31)).le.trans ?_
    rw [pow_succ]
    have hpow : 1 ≤ smoothR m^31 := one_le_pow₀ h
    linarith only [hpow,mul_le_mul_of_nonneg_left hr (zero_le_one.trans hpow)]
  calc
    _ ≤ 3 * ((smoothR m^32)^2 * (smoothR m^32)^2) := by gcongr
    _ < smoothR m * ((smoothR m^32)^2 * (smoothR m^32)^2) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = smoothR m^129 := by ring
    _ ≤ _ := hs
#print axioms manyPairSampleSize
end Q484.JointCrystal
