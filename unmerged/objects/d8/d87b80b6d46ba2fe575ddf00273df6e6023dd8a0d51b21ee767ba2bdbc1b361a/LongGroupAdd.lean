import Q484.HeightDisk.ChordFormal
import Q484.HeightDisk.ScaledValue
import Q484.HeightDisk.PointGroup
import Q484.HeightDisk.PointFiber
import Q484.HeightDisk.GenericAdd

namespace Q484.HeightDisk
open scoped Classical
open PowerSeries Q484.HeightGrid
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2400000

theorem longGroupAdd (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q r : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hr : ‖r‖ ≤ ((p:ℝ)^6)⁻¹) :
    longGroupPoint E W T (q+r) = longGroupPoint E W T q + longGroupPoint E W T r := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  refine genericAdd (longGroupPoint E W T) (longPointX E W T) (by positivity)
    (longGroupPoint_zero E W T) (pointFiber p E W T h1 h2 h3 h4 h6 hw hflow) ?_ q r hq hr
  intro a b ha hb han hbn hn hx
  have hab : ‖a+b‖ ≤ ((p:ℝ)^6)⁻¹ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  have hs : a+b ≠ 0 := by
    intro h
    apply hn
    linear_combination (a-b)*h
  have eq (z : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (hnz : z ≠ 0) :
      E.toAffine.Equation (longPointX E W T z) (longPointY E W T z) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    linear_combination (longPoint p E W T h1 h2 h3 h4 h6 hw hflow z hz hnz).1
  let F := longX W⁻¹ T E.b₂
  obtain ⟨h0,he⟩ := longX_equation E W T hw hflow
  obtain ⟨hcx,hcy⟩ := chordFormal F _ _ a b han hbn hn h0 he
  obtain ⟨ha0,hA,ht,ha1,ht1,hB,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  obtain ⟨hf,_,hy,_⟩ := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 hA ht ha1 ht1 hB
  have hf' := hf.mono hp1.le (le_self_pow₀ hp1.le (by decide : (2:ℕ) ≠ 0))
  have hne : hValue F a/a^2 ≠ hValue F b/b^2 := fun h => hx (congrArg (· - E.b₂/12) h)
  have hc := scaledValue F a b (hf'.mem_valueRing hp1 ha) (hy.mem_valueRing hp1 ha)
    (hf'.mem_valueRing hp1 hb) (hy.mem_valueRing hp1 hb)
    (hf'.mem_valueRing hp1 hab) (hy.mem_valueRing hp1 hab) hcx hcy hne
  have hX (z : K) : longShortX E W T z = hValue F z/z^2 := by
    unfold longShortX longPointX F
    ring
  have hY (z : K) : longShortY E W T z = -2*hValue (ySeries F) z/z^3 := by
    unfold longShortY longPointY F
    ring
  symm
  refine longGroupPoint_add E W T a b han hbn hs (eq a ha han) (eq b hb hbn)
    (eq _ hab hs) hx ?_ ?_
  · simp only [hX,hY]
    exact hc.1
  · simp only [hX,hY]
    exact hc.2

#print axioms longGroupAdd
end Q484.HeightDisk

