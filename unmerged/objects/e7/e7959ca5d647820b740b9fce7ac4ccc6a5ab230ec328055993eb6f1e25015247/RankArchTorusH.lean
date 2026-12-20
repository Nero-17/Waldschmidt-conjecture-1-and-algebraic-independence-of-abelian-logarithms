import Q484.HeightFull.TranslatedHValue
import Q484.HeightFull.CommonFrame
import Q484.HeightFull.LongReceiveValue
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1200000
theorem rankArchTorusH (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x : ℕ → K) (b : K) (hx : ∀ m, ‖x m‖ ≤ ((p:ℝ)^3)^(m+1)) (hb : ‖b‖ ≤ (p:ℝ)^3)
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    let F := longX W⁻¹ T E.b₂
    hValue (scalarSeries F * hExpSeries (hJetKernel x b)) q =
      hValue (sSeries F) q / hValue (sigmaSeries F) q *
        NormedSpace.exp (hValue (hJetKernel x b) q) := by
  obtain ⟨ha0,ha,ht,ha1,ht1,hb₂,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  obtain ⟨_,_,_,hs,_,he,hc⟩ := longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb₂
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  dsimp only
  rw [jet_hValue_exp p x b _ hx hb hc q hq]
  exact congrArg (fun a => a * _) (unitRatio hp2 (hs.mono (one_le_pow₀ hp1)
    (pow_le_pow_right₀ hp1 (by decide))) he hq)
#print axioms rankArchTorusH
end Q484.HeightDisk
