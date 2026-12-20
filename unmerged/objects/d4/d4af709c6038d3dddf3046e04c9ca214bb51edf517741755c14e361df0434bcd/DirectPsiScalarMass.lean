import Q484.SignedFull.DirectPsiUnitInverse
import Q484.SignedFull.DirectPsiUnitMul
import Q484.SignedFull.DirectPsiUnitY
import Q484.SignedFull.DirectPsiUnitLog
import Q484.HeightDisk.LongUnits
namespace Q484.Signed.Direct
open PowerSeries Q484.HeightDisk
variable {K : Type} [NormedField K] [CharZero K]
theorem psiScalarSeries_mass (φ : K →+* ℂ) (F : PowerSeries K)
    {B : ℝ} (hB : 1 ≤ B) (h0 : constantCoeff F = 1)
    (hf : ∀ h, ‖φ (coeff h F)‖ ≤ B^h) :
    constantCoeff (scalarSeries F) = 1 ∧
    (∀ h, ‖φ (coeff h (scalarSeries F))‖ ≤ (32*B)^h) ∧
    (∀ h, ‖φ (coeff h (scalarSeries F)⁻¹)‖ ≤ (32*B)^h) := by
  have hy : constantCoeff (ySeries F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact ySeries_zero F (by rwa [coeff_zero_eq_constantCoeff])
  have hs : constantCoeff (sigmaSeries F) = 1 := Q484.HeightGrid.hExpSeries_constant (sigmaLog_constantCoeff F)
  have hu : constantCoeff (scalarSeries F) = 1 := by
    simp [scalarSeries,sSeries,h0,hy,hs]
  have hi := psiUnitInverse_mass φ (by linarith : 1 ≤ 2*B) hy (psiUnitY φ F hB hf)
  have hj := psiUnitInverse_mass φ hB hs (psiSigmaSeries_bound φ F (by linarith : 0 ≤ B) hf)
  have hS : ∀ h, ‖φ (coeff h (sSeries F))‖ ≤ (8*B)^h := by
    rw [show 8*B = 2*(2*(2*B)) by ring]
    exact psiUnitMul φ _ _ (by linarith) (fun h => (hf h).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _)) hi
  have hU : ∀ h, ‖φ (coeff h (scalarSeries F))‖ ≤ (16*B)^h := by
    rw [show 16*B = 2*(8*B) by ring]
    exact psiUnitMul φ _ _ (by linarith) hS (fun h => (hj h).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _))
  refine ⟨hu,fun h => (hU h).trans (pow_le_pow_left₀ (by linarith) (by linarith) _),?_⟩
  rw [show 32*B = 2*(16*B) by ring]
  exact psiUnitInverse_mass φ (by linarith) hu hU
#print axioms psiScalarSeries_mass
end Q484.Signed.Direct
