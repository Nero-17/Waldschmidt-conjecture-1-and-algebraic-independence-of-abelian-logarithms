import Q484.SignedFull.DirectPsiLongUniform
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth
open PowerSeries
set_option maxHeartbeats 1200000 in
theorem psiChartSeries_uniform (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = subst (X*T) (longField E W)) (n₀ : ℕ) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {F I J : Type} [Field F] [CharZero F] {K : PsiAxis I → Type}
      (φ : F →+* ℂ) (row col : J → I) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
      (h : ℕ) (t : MarkParam I J →₀ ℕ),
      simplexMass (MvPolynomial.map φ (chosenTotalCoeff
        (psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
          (PowerSeries.map (algebraMap ℚ F) u) e p) h t)) ≤
        simplexMass (MvPolynomial.map φ p) * 2^p.totalDegree * C₀^h := by
  intro u
  obtain ⟨B,hB,h⟩ := psiLongScalar_uniform E W T hw hflow
  let D := max B (max ((8 + ‖algebraMap ℚ ℂ (E.c₄/12) / 2‖) * n₀ + n₀)
    (psiHKernelBound (algebraMap ℚ ℂ) (E.c₄/12)))
  have hBD : B ≤ D := le_max_left _ _
  refine ⟨128*D,by linarith,?_⟩
  intro F I J _ _ K φ row col e p j t
  obtain ⟨_,hu,hv⟩ := h φ
  refine psiChartSeries_mass φ _ _ _ _ _ _ _ (hB.trans hBD) ?_ ?_
    (fun k => (hu k).trans (pow_le_pow_left₀ (by linarith) hBD k))
    (fun k => (hv k).trans (pow_le_pow_left₀ (by linarith) hBD k)) j t
  · rw [map_div₀,map_ofNat,← RingHom.comp_apply,
      Subsingleton.elim (φ.comp (algebraMap ℚ F)) (algebraMap ℚ ℂ)]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [psiHKernelBound_rat]
    exact (le_max_right _ _).trans (le_max_right _ _)
#print axioms psiChartSeries_uniform
end Q484.Signed.Direct
