import Q484.HeightDisk.PointDerivativeY
import Q484.HeightDisk.ParamVelocity

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem longVelocity (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    let t := q*hValue T q
    let w := if q = 0 then 0 else -1 / longPointY E W T q
    w = t^3 + E.a₁*t*w + E.a₂*t^2*w + E.a₃*w^2 + E.a₄*t*w^2 + E.a₆*w^3 ∧
    ‖w‖ = ‖q‖^3 ∧ HasDerivAt (fun z => z*hValue T z)
      (1 - E.a₁*t - E.a₂*t^2 - 2*E.a₃*w - 2*E.a₄*t*w - 3*E.a₆*w^2) q := by
  by_cases hne : q = 0
  · subst q
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
    have ht := (modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow).2.2.1
    have ht0 : hValue T 0 = 1 := by
      unfold hValue
      rw [tsum_eq_single 0]
      · simp [coeff_zero_eq_constantCoeff,ht.1]
      · intro i hi
        simp [zero_pow hi]
    have hd := (ht.mono hp1.le (le_self_pow₀ hp1.le (by decide : (2:ℕ) ≠ 0))).hasDerivAt hp1 hq
    simp only [if_pos rfl,zero_mul,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero,sub_zero,norm_zero,true_and]
    have h := (hasDerivAt_id' (0:K)).mul hd
    rw [ht0,one_mul,zero_mul,add_zero] at h
    exact h
  dsimp only
  rw [if_neg hne]
  obtain ⟨he,_,_,hn,ht,hs⟩ := longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
  refine ⟨?_,hs,paramVelocity p E W T h1 h2 h3 h4 h6 hw hflow q hq hne
    (pointDerivative p E W T h1 h2 h3 h4 h6 hw hflow q hq hne)
    (pointDerivativeY p E W T h1 h2 h3 h4 h6 hw hflow q hq hne)⟩
  rw [ht]
  exact (affineChartVelocity E _ _ hn he).1

#print axioms longVelocity
end Q484.HeightDisk

