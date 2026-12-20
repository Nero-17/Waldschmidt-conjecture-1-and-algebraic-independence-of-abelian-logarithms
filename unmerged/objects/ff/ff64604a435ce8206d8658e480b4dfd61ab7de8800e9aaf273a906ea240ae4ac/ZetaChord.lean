import Q484.HeightDisk.ZetaFormal
import Q484.HeightDisk.ValueZetaRing
import Q484.HeightDisk.ZetaValue
import Q484.HeightDisk.PointGroup
import Q484.HeightDisk.PointFiber
import Q484.HeightDisk.LongEquation

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1800000

theorem zetaChord (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q r : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hr : ‖r‖ ≤ ((p:ℝ)^6)⁻¹)
    (hqn : q ≠ 0) (hrn : r ≠ 0) (hne : q^2 ≠ r^2) :
    longL E W T (q+r) = longL E W T q + longL E W T r +
      (longShortY E W T q-longShortY E W T r)/(2*(longShortX E W T q-longShortX E W T r)) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hs : (p:ℝ) ≤ (p:ℝ)^2 := le_self_pow₀ hp1.le (by decide)
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  obtain ⟨hf,hl,hy,_⟩ := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb
  let F := longX W⁻¹ T E.b₂
  have mx (t : K) (h : ‖t‖ ≤ ((p:ℝ)^6)⁻¹) : scaledX F t ∈ valueRing (1 : K) :=
    (valueRing 1).mul_mem (C_mem_valueRing _ _)
      (rescale_mem_valueRing ((hf.mono hp1.le hs).mem_valueRing hp1 h))
  have my (t : K) (h : ‖t‖ ≤ ((p:ℝ)^6)⁻¹) : scaledY F t ∈ valueRing (1 : K) :=
    (valueRing 1).mul_mem (C_mem_valueRing _ _) (rescale_mem_valueRing (hy.mem_valueRing hp1 h))
  have ex (t : K) : hValue (scaledX F t) 1 = longShortX E W T t := by
    rw [hValue_scaledX, longShortX, longPointX, sub_add_cancel, div_eq_mul_inv, mul_comm]
  have ey (t : K) : hValue (scaledY F t) 1 = longShortY E W T t := by
    rw [hValue_scaledY, longShortY, longPointY]
    unfold F
    ring
  have hn : hValue (scaledX F q) 1 ≠ hValue (scaledX F r) 1 := by
    rw [ex,ex,longShortX,longShortX]
    intro hh
    apply hne
    rcases pointFiber p E W T h1 h2 h3 h4 h6 hw hflow q r hq hr hqn hrn
      (add_right_cancel hh) with h|h <;> rw [h] <;> ring
  have hqr : q+r ≠ 0 := by
    intro h
    exact hne (by rw [eq_neg_of_add_eq_zero_left h, neg_sq])
  have hsqr : ‖q+r‖ ≤ ((p:ℝ)^6)⁻¹ := (IsUltrametricDist.norm_add_le_max q r).trans (max_le hq hr)
  obtain ⟨hz,ez⟩ := zetaValue p E W T h1 h2 h3 h4 h6 hw hflow (q+r) hsqr hqr
  obtain ⟨hu,eu⟩ := zetaValue p E W T h1 h2 h3 h4 h6 hw hflow q hq hqn
  obtain ⟨hv,ev⟩ := zetaValue p E W T h1 h2 h3 h4 h6 hw hflow r hr hrn
  obtain ⟨h0,he⟩ := longX_equation E W T hw hflow
  have hvv := valueZetaRing (mx q hq) (my q hq) (mx r hr) (my r hr) hz hu hv
    (zetaFormal F _ _ q r hqn hrn hne h0 hl he) hn
  rwa [ez,eu,ev,ey,ey,ex,ex] at hvv

#print axioms zetaChord
end Q484.HeightDisk
