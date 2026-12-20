import Q484.HeightFull.ChosenLongParamNorm
import Q484.Height.BernardiCoordinates
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid Q484.Height WeierstrassCurve.Affine
variable (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve.Affine ℤ)
local notation "E" => WeierstrassCurve.map W (Int.castRingHom ℚ_[p])

variable [(WeierstrassCurve.map W (Int.castRingHom ℚ)).IsElliptic] [(E).IsElliptic]
noncomputable def markedOrbitPointCast :
    (W.map (Int.castRingHom ℚ)).Point →+ (W.map (Int.castRingHom ℚ_[p])).Point :=
  Point.map (W' := W) (Rat.castHom ℚ_[p]).toIntAlgHom

theorem markedOrbitPointCast_injective : Function.Injective (markedOrbitPointCast p W) :=
  Point.map_injective (W' := W) (Rat.castHom ℚ_[p]).toIntAlgHom

theorem markedOrbitPointCast_coords
    (U T : PowerSeries ℚ_[p]) (hw : LongWEquation E U)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E U))
    (P : (W.map (Int.castRingHom ℚ)).Point)
    (z : ℚ_[p]) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (hn : z ≠ 0)
    (he : markedOrbitPointCast p W P = longGroupPoint E U T z) :
    (bernardiX P : ℚ_[p]) = longPointX E U T z ∧
    (bernardiY P : ℚ_[p]) = longPointY E U T z := by
  have h := longPoint p E U T
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₁)
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₂)
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₃)
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₄)
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₆) hw hflow z hz hn
  have eq : (E).toAffine.Equation (longPointX E U T z) (longPointY E U T z) := by
    rw [equation_iff]
    linear_combination h.1
  rw [longGroupPoint_some E U T z hn eq] at he
  cases P with
  | zero => unfold markedOrbitPointCast at he; rw [Point.map_zero] at he; contradiction
  | some x y hxy =>
    unfold markedOrbitPointCast at he
    rw [Point.map_some] at he
    exact Point.some.inj he

#print axioms markedOrbitPointCast_coords
end Q484.HeightDisk

