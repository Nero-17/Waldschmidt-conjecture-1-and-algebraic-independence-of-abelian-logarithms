import Q484.ChartFull.LongDenNorm
import Q484.HeightFull.ChosenLongParamNorm

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid Q484.Height

theorem markedOrbitLocalDen (p : ℕ) [hp : Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : ℚ_[p]) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (A : WeierstrassCurve.Affine ℤ) (P : (A.map (Int.castRingHom ℚ)).Point)
    (hx : (bernardiX P : ℚ_[p]) = longPointX E W T q)
    (hy : (bernardiY P : ℚ_[p]) = longPointY E W T q) :
    ‖((Nat.sqrt (bernardiX P).den : ℚ) : ℚ_[p])‖ = ‖q‖ := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hlt := hq.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide : 6 ≠ 0)))
  have hlarge : 1 < ‖(bernardiX P : ℚ_[p])‖ := by
    rw [hx, (longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hn).2.1]
    exact one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hn) 2) |>.mpr
      (pow_lt_one₀ (norm_nonneg q) hlt (by decide))
  rw [Rat.cast_natCast, Q484.Signed.long_den_norm A P hlarge, hx, hy]
  exact longPoint_param_norm p E W T h1 h2 h3 h4 h6 hw hflow q hq hn

#print axioms markedOrbitLocalDen
end Q484.HeightDisk
