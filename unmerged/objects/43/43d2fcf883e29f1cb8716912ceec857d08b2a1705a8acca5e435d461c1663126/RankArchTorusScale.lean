import Q484.HeightFull.GridParameterDisk
import Q484.HeightFull.LongReceiveValue
import Q484.HeightDisk.PointGroup

namespace Q484.Height.MarkedProjection
open PowerSeries Q484.HeightDisk Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods
set_option maxHeartbeats 1800000
variable {K L M : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) [NontriviallyNormedField M] [CharZero M]
    [IsUltrametricDist M] [CompleteSpace M]

theorem rankArchTorusScale (σ : L →+* M) (P : Point (W.baseChange L))
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] M]
    (E : WeierstrassCurve M) [E.IsElliptic] (U T : PowerSeries M)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E U)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E U))
    (q : M) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (hx : σ (gridAffineX W P) = longShortX E U T q)
    (hy : σ (gridAffineY W P) = longShortY E U T q) :
    σ (gridParameter W P) ≠ 0 ∧
    σ (gridParameter W P) = q * hValue (sSeries (longX U⁻¹ T E.b₂)) q := by
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E U T h1 h2 h3 h4 h6 hw hflow
  obtain ⟨hf,_,hY,hs,_⟩ := longUnits p U⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have eq := longReceiveValue p E U T h1 h2 h3 h4 h6 hw hflow q hq hn
  have scale := gridParameterDisk W σ P hp2 _ hf hY q hq hn
    (hx.trans eq.2.1.symm) (hy.trans eq.2.2.1.symm)
  refine ⟨?_, scale⟩
  rw [scale]
  exact discSection_ne hp2 (hs.mono (one_le_pow₀ hp1)
    (pow_le_pow_right₀ hp1 (by decide))) q hq hn

#print axioms rankArchTorusScale
end Q484.Height.MarkedProjection

