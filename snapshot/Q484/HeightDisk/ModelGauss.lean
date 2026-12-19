import Q484.HeightDisk.ModelFrame

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1700000

theorem modelGauss (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    {x y b : ℕ → K} {g₂ u v : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^2) (hy : ‖y 0‖ ≤ (p:ℝ)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^2) (hg : g₂ / 2 = 6 * (E.b₂ / 12)^2 - E.b₄)
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) :
    let S := scalarSeries (longX W⁻¹ T E.b₂) *
      hExpSeries (hJetKernel (jetShift x u) (jetShiftB b u v 0))
    UnitBound ((p:ℝ)^5) S ∧ UnitBound ((p:ℝ)^5) S⁻¹ ∧
    (∀ n : ℕ, ‖coeff n S‖ * (((p:ℝ)^6)⁻¹)^n ≤ ((p:ℝ)⁻¹)^n ∧
      ‖coeff n S⁻¹‖ * (((p:ℝ)^6)⁻¹)^n ≤ ((p:ℝ)⁻¹)^n) ∧
    ∀ q : K, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ → hValue S q * hValue S⁻¹ q = 1 := by
  obtain ⟨ha0,ha,ht0,ha1,ht1,hb₂,hb₄⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  exact translatedGauss p W⁻¹ T E.a₁ E.b₂ ha0 ha ht0 ha1 ht1 hb₂ jet hx hy hb
    (norm_g₂_long p E.b₂ E.b₄ g₂ hb₂ hb₄ hg) hu hv

#print axioms modelGauss
end Q484.HeightDisk
