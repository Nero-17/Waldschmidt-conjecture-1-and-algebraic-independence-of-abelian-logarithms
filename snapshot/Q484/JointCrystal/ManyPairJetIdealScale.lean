import Q484.JointCrystal.ManyPairJetIdealPrice
import Q484.SingleCrystal.StreamWideLimit
import Q484.Scales.CoordinateInitial
namespace Q484.JointCrystal
open Q484.Scales Filter
set_option maxHeartbeats 1800000

theorem manyPairJetIdealScale {m Δ : ℕ → ℕ} (h : PaperScale m Δ)
    (a c : ℝ) (e : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let T := precision a (m i) (Δ i) * R^c
      ∀ {price : ℝ} {D J : ℕ}, price ≤ T → (D:ℝ) ≤ T → (J:ℝ) ≤ T →
        price + (D + (e:ℝ)*J)*R^132 + J*C + J*Real.log J ≤
          precision a (m i) (Δ i) * R^(c+135) := by
  have ht := smooth_top.comp h.m_top
  filter_upwards [ht.eventually (eventually_ge_atTop 5),
    ht.eventually (eventually_ge_atTop (e:ℝ)),ht.eventually (eventually_ge_atTop C),
    h.precision_square a c,h.m_top.eventually (grid_size (show 0 < 1 by decide) 2),
    (h.U_R 1 1 zero_lt_one).def zero_lt_one] with i hr he hc hs hu hb
  intro R T price D J hp hd hj
  have hR : 0 < R := smoothR_pos _
  have hU : (auxU 1 (m i):ℝ) ≤ R := by
    rw [Real.rpow_one,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
      Nat.abs_cast,abs_of_pos (smoothR_pos _),one_mul] at hb
    exact hb
  have hl : Real.log J ≤ R := by
    by_cases hz : J = 0
    · simpa [hz] using hR.le
    have hle : (J:ℝ) ≤ (2:ℝ)^(auxU 1 (m i)) :=
      (hj.trans hs).trans (by exact_mod_cast hu)
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])).trans hU
  rw [Real.rpow_add hR,← mul_assoc,show (135:ℝ) = ↑(135:ℕ) by norm_num,Real.rpow_natCast]
  exact manyPairJetIdealPrice hr ((Nat.cast_nonneg _).trans hj) hp hd hj he hc hl

#print axioms manyPairJetIdealScale
end Q484.JointCrystal
