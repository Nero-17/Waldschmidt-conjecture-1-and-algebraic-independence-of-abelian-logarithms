import Q484.HeightFull.ChosenLongParamNorm
import Q484.Height.BernardiActualLog
namespace Q484.HeightDisk
open Q484.Signed PowerSeries Q484.HeightGrid Q484.Height WeierstrassCurve.Affine
variable (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve.Affine ℤ)
local notation "E" => WeierstrassCurve.map W (Int.castRingHom ℚ_[p])

open scoped Classical
theorem markedOrbitLocalActual [(E).IsElliptic]
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (U T : PowerSeries ℚ_[p]) (hw : LongWEquation E U)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E U))
    (P : (W.map (Int.castRingHom ℚ)).Point)
    (z : ℚ_[p]) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (hn : z ≠ 0)
    (he : bernardiActualPoint W p P = longGroupPoint E U T z) :
    bernardiActualLog W p d (bernardiActualPoint W p P) =
      bernardiInverseT p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
        (-longPointX E U T z / (longPointY E U T z +
          ((E).a₁ * longPointX E U T z + (E).a₃)/2)) := by
  have h := longPoint p E U T
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₁)
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₂)
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₃)
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₄)
    (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₆) hw hflow z hz hn
  have eq : (E).toAffine.Equation (longPointX E U T z) (longPointY E U T z) := by
    rw [equation_iff]
    linear_combination h.1
  have hy : longPointY E U T z ≠ 0 := by
    have hm := longPoint_param_norm p E U T
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₁)
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₂)
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₃)
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₄)
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] W.a₆) hw hflow z hz hn
    intro hzero
    rw [hzero,div_zero,norm_zero] at hm
    exact hn (norm_eq_zero.mp hm.symm)
  rw [he,longGroupPoint_some E U T z hn eq]
  exact congrArg (bernardiInverseT p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d))
    (bernardi_projective_t W p (longPointX E U T z) _ hy)

#print axioms markedOrbitLocalActual
end Q484.HeightDisk

