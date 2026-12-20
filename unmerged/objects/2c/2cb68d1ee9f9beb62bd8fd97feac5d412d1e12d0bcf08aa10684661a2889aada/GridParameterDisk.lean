import Q484.HeightFull.DiscFrameMark
import Q484.HeightFull.GridPhysicalValues

namespace Q484.Height.MarkedProjection
open PowerSeries Q484.HeightDisk Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods
noncomputable section
set_option maxHeartbeats 1800000
variable {K L M : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) [NontriviallyNormedField M] [CharZero M]
    [IsUltrametricDist M] [CompleteSpace M]

theorem gridParameterDisk (τ : L →+* M) (Q : Point (W.baseChange L))
    {p : ℝ} (hp : 2 ≤ p) (F : PowerSeries M)
    (hx : UnitBound p F) (hy : UnitBound (p^2) (ySeries F))
    (z : M) (hz : ‖z‖ ≤ (p^6)⁻¹) (zn : z ≠ 0)
    (eqX : τ (gridAffineX W Q) = hValue F z / z^2)
    (eqY : τ (gridAffineY W Q) = -2 * hValue (ySeries F) z / z^3) :
    τ (gridParameter W Q) = discSection (sSeries F) z := by
  have hp1 : 1 ≤ p := by linarith
  have hx3 := hx.mono hp1 (le_self_pow₀ hp1 (by decide : (3:ℕ) ≠ 0))
  have hy3 := hy.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3))
  have hn : hValue (ySeries F) z ≠ 0 :=
    norm_ne_zero_iff.mp (((hy3.disk hp (by decide)).1.norm_hValue hz).trans_ne one_ne_zero)
  rw [gridParameter,map_div₀,map_mul,map_neg,map_ofNat,eqX,eqY,discSection,sSeries,
    unitRatio hp hx3 hy3 hz]
  field_simp

#print axioms gridParameterDisk
end
end Q484.Height.MarkedProjection
