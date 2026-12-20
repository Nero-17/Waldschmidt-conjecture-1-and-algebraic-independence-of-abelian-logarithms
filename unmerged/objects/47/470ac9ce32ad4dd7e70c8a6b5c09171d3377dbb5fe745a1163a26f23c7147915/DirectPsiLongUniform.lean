import Q484.SignedFull.DirectPsiLongScalar
import Q484.SignedFull.DirectPsiFullMass
namespace Q484.Signed.Direct
open PowerSeries Q484.HeightDisk
theorem psiLongScalar_uniform (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = subst (X*T) (longField E W)) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {F : Type} [Field F] [CharZero F] (φ : F →+* ℂ),
      constantCoeff (PowerSeries.map (algebraMap ℚ F) u) = 1 ∧
      (∀ h, ‖φ (coeff h (PowerSeries.map (algebraMap ℚ F) u))‖ ≤ B^h) ∧
      (∀ h, ‖φ (coeff h (PowerSeries.map (algebraMap ℚ F) u)⁻¹)‖ ≤ B^h) := by
  intro u
  obtain ⟨hu,B,hB,hf,_⟩ := psiLongScalar_mass (algebraMap ℚ ℂ) E W T hw hflow
  refine ⟨2*B,by linarith,?_⟩
  intro F _ _ φ
  have hc : constantCoeff (PowerSeries.map (algebraMap ℚ F) u) = 1 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
    exact (congrArg (algebraMap ℚ F) hu).trans (map_one _)
  have hh (h : ℕ) : ‖φ (coeff h (PowerSeries.map (algebraMap ℚ F) u))‖ ≤ B^h := by
    rw [coeff_map, ← RingHom.comp_apply]
    rw [Subsingleton.elim (φ.comp (algebraMap ℚ F)) (algebraMap ℚ ℂ)]
    exact hf h
  exact ⟨hc,fun h => (hh h).trans (pow_le_pow_left₀ (by linarith) (by linarith) _),
    psiUnitInverse_mass φ hB hc hh⟩

theorem psiHKernelBound_rat {F : Type} [Field F] [CharZero F] (φ : F →+* ℂ) (g₂ : ℚ) :
    psiHKernelBound φ (algebraMap ℚ F g₂) = psiHKernelBound (algebraMap ℚ ℂ) g₂ := by
  unfold psiHKernelBound
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  fin_cases i <;> simp [psiHZ,map_div₀,map_ofNat]
#print axioms psiLongScalar_uniform
#print axioms psiHKernelBound_rat
end Q484.Signed.Direct
