import Q484.HeightDisk.LongAffineValue
import Q484.HeightDisk.FrameRatio
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1800000
theorem longReceiveValue (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0) :
    let F := longX W⁻¹ T E.b₂
    let s := q * hValue (sSeries F) q
    let xq := hValue F q / q^2
    let yq := (-2) * hValue (ySeries F) q / q^3
    let x := xq - E.b₂/12
    let y := (yq - E.a₁*x - E.a₃)/2
    s = -2*xq/yq ∧ xq = x + E.b₂/12 ∧ yq = 2*y + E.a₁*x + E.a₃ ∧
      (y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆) ∧
      q * hValue T q * y = -x ∧ ‖q * hValue T q‖ = ‖q‖ := by
  intro F s xq yq x y
  refine ⟨?_,by unfold x; ring,by unfold y; ring,
    longAffineValue p E W T h1 h2 h3 h4 h6 hw hflow q hq hne⟩
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  obtain ⟨hf,_,hy,_⟩ := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hs : hValue (sSeries F) q = hValue F q / hValue (ySeries F) q :=
    unitRatio (by exact_mod_cast hp.out.two_le : 2 ≤ (p:ℝ))
      (hf.mono hp1 (le_self_pow₀ hp1 (by decide)))
      (hy.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (by decide))) hq
  unfold s xq yq
  rw [hs]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
#print axioms longReceiveValue
end Q484.HeightDisk
