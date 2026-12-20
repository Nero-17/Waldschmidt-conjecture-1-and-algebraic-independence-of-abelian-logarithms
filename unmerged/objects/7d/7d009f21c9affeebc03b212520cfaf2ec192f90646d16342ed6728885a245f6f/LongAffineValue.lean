import Q484.HeightDisk.LongParamValue
import Q484.HeightDisk.ValueAffine
import Q484.HeightDisk.FlowUnit

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1800000

theorem UnitBound.mem_valueRing {p : ℝ} {P : PowerSeries K}
    (hs : UnitBound (p^2) P) (hp : 1 < p) {q : K} (hq : ‖q‖ ≤ (p^6)⁻¹) :
    P ∈ valueRing q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr : p^2 * ‖q‖ < 1 := by
    calc
      _ ≤ p^2 * (p^6)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (p^4)⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide))
  exact hValue_summable (A := 1) (B := p^2) (P := P)
    (fun n => by simpa only [one_mul] using hs.2 n) (by positivity) hr

theorem longAffineValue (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0) :
    let F := longX W⁻¹ T E.b₂
    let x := hValue F q / q^2 - E.b₂/12
    let y := (-2 * hValue (ySeries F) q / q^3 - E.a₁*x - E.a₃)/2
    let t := q * hValue T q
    (y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆) ∧
      t*y = -x ∧ ‖t‖ = ‖q‖ := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hs : (p:ℝ) ≤ (p:ℝ)^2 := le_self_pow₀ hp1.le (by decide)
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  obtain ⟨hf,_,hy,_⟩ := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb
  obtain ⟨he,hpar⟩ := longParamValue E W T hw ht.1 hflow q
    ((ht.mono hp1.le hs).mem_valueRing hp1 hq)
    ((hf.mono hp1.le hs).mem_valueRing hp1 hq) (hy.mem_valueRing hp1 hq)
  obtain ⟨hc,hd⟩ := valueAffine E q _ _ _ hne he hpar
  refine ⟨hc,hd,?_⟩
  rw [norm_mul,(flowUnit p E W T h1 h2 h3 h4 h6 hw hflow).2 q hq,mul_one]

#print axioms longAffineValue
end Q484.HeightDisk
