import Q484.JointCrystal.ManyPairChart
import Q484.Scales.Simultaneous

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Scales Filter
open scoped Classical

private theorem manyPairChartScale {k : ℕ} (hk : 0 < k) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {X : Type} [Fintype X] (bad : Finset X),
      bad.card * (m ^ k)^2 ≤ C * Nat.card X →
      bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card X := by
  have ho := exp_little (F := smoothR) (G := fun m => (m:ℝ))
    (Eventually.of_forall smoothR_pos) tendsto_natCast_atTop_atTop smooth_log_nat
    ((40:ℕ):ℝ) zero_lt_one
  filter_upwards [ho.def zero_lt_one, eventually_ge_atTop (C + 1)] with m hj hm
  have hr := smoothR_pos m
  have hs : smoothR m^40 ≤ (m : ℝ) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ smoothR m^40),
      Nat.abs_cast, one_mul] using hj
  have hm' := Nat.le_self_pow hk.ne' m
  have hp : 0 < m ^ k := by omega
  have hc : C ≤ m ^ k := by omega
  have ht : ⌊smoothR m⌋₊^40 ≤ m ^ k := by
    refine le_trans ?_ hm'
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr.le) _).trans hs
  intro X inst bad hb
  rw [Nat.card_eq_fintype_card] at hb
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = bad.card * ((m ^ k) * ⌊smoothR m⌋₊^40) := by ring
    _ ≤ bad.card * (m ^ k)^2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
    _ ≤ C * Fintype.card X := hb
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem manyPairChartEventually {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (h : Fin d ≃ Letter ι) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))],
      (manyPairChartSet h (m^(2*n))).card * ⌊smoothR m⌋₊^40 ≤
        Fintype.card (Fin d → ZMod (m^(2*n))) := by
  filter_upwards [manyPairChartScale (k:=2*n) (by omega)
    (Fintype.card (Option ι × Fin 2))] with m size
  intro inst
  exact size _ (manyPairChartBound h _)

#print axioms manyPairChartEventually
end Q484.JointCrystal
