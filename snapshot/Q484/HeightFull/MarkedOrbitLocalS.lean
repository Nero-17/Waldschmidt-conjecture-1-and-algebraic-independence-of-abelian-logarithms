import Q484.HeightFull.ChosenShortParam
import Q484.HeightFull.ChosenLongParamNorm
import Q484.Height.BernardiCoordinates

namespace Q484.HeightFull
open PowerSeries Q484.HeightDisk Q484.HeightGrid Q484.Height
noncomputable section
set_option maxHeartbeats 1500000

def markedOrbitS (M : WeierstrassCurve ℚ) (P : M.toAffine.Point) : ℚ :=
  -2 * (bernardiX P + M.b₂ / 12) / (2 * bernardiY P + M.a₁ * bernardiX P + M.a₃)

theorem markedOrbitLocalS (p : ℕ) [hp : Fact p.Prime]
    (M : WeierstrassCurve ℚ) (P : M.toAffine.Point)
    (E : WeierstrassCurve ℚ_[p]) (hE : E = M.map (algebraMap ℚ ℚ_[p]))
    (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : ℚ_[p]) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (hx : (bernardiX P : ℚ_[p]) = longPointX E W T q)
    (hy : (bernardiY P : ℚ_[p]) = longPointY E W T q) :
    markedOrbitS M P ≠ 0 ∧
    (markedOrbitS M P : ℚ_[p]) = -2 * longShortX E W T q / longShortY E W T q ∧
    ‖(markedOrbitS M P : ℚ_[p])‖ = ‖q‖ := by
  have ha : (M.a₁ : ℚ_[p]) = E.a₁ := by rw [hE]; rfl
  have hc : (M.a₃ : ℚ_[p]) = E.a₃ := by rw [hE]; rfl
  have hb : (M.b₂ : ℚ_[p]) = E.b₂ := by rw [hE, WeierstrassCurve.map_b₂]; rfl
  have eq : (markedOrbitS M P : ℚ_[p]) =
      -2 * longShortX E W T q / longShortY E W T q := by
    unfold markedOrbitS longShortX longShortY
    push_cast
    rw [hx, hy, ha, hc, hb]
  have h := longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hn
  have ht := longPoint_param_norm p E W T h1 h2 h3 h4 h6 hw hflow q hq hn
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hr : ((p:ℝ)^6)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
  have hs := chosenShortParam p E W T h1 h2 h3 h4 h6 hw hflow
    (longPointX E W T q) (longPointY E W T q) h.1 h.2.2.2.1
    (h.2.2.2.2.2.trans_lt (pow_lt_one₀ (norm_nonneg q) (hq.trans_lt hr) (by decide)))
    (ht.trans_le hq)
  refine ⟨Rat.cast_ne_zero.mp (eq.trans_ne hs.2.2.1), eq, ?_⟩
  rw [eq]
  exact hs.2.2.2.trans ht

#print axioms markedOrbitLocalS
end
end Q484.HeightFull
