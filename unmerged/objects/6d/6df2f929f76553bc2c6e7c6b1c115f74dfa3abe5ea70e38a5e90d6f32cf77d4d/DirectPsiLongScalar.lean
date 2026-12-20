import Q484.SignedFull.DirectPsiScalarMass
import Q484.SignedFull.DirectPsiUnitX
import Q484.SignedFull.DirectPsiUnitRec
import Q484.HeightDisk.LongEquation
namespace Q484.Signed.Direct
open PowerSeries Q484.HeightDisk
variable {K : Type} [NormedField K] [CharZero K]
theorem psiLongScalar_mass (φ : K →+* ℂ) (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = subst (X*T) (longField E W)) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    constantCoeff u = 1 ∧ ∃ B : ℝ, 1 ≤ B ∧
      (∀ h, ‖φ (coeff h u)‖ ≤ B^h) ∧ (∀ h, ‖φ (coeff h u⁻¹)‖ ≤ B^h) := by
  intro u
  obtain ⟨h0,he⟩ := longX_equation E W T hw hflow
  obtain ⟨B,hB,hf⟩ := psiUnitRec (fun i => φ (coeff i (longX W⁻¹ T E.b₂)))
    (by rw [coeff_zero_eq_constantCoeff,h0,map_one]) (psiUnitX_rec φ _ _ _ h0 he)
  obtain ⟨hu,ha,hb⟩ := psiScalarSeries_mass φ _ hB h0 hf
  exact ⟨hu,32*B,by linarith,ha,hb⟩
#print axioms psiLongScalar_mass
end Q484.Signed.Direct
