import Q484.SingleCrystal.ChainResidueDomain
namespace Q484.Height.FW
open MeasureTheory Set
noncomputable section
private theorem residueShift (a : ℝ) (f : ℝ → ℂ) :
    (∫ x in (0 : ℝ)..1, f (a+x)) = ∫ x in Ioo a (a+1), f x := by
  rw [intervalIntegral.integral_comp_add_left f a, add_zero,
    intervalIntegral.integral_of_le (by linarith : a ≤ a+1),integral_Ioc_eq_integral_Ioo]

theorem chainResidueDomain (P : Periods) (a b : ℝ) (G : ℂ → ℂ) (hc : Continuous G)
    (h : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      G ((residueCoord P).symm (a+x,b+y))) = 0) :
    (∫ z in residueDomain P a b, G z) = 0 := by
  let f := residueCoord P
  let e := f.toHomeomorph.toMeasurableEquiv
  let R := Ioo a (a+1) ×ˢ Ioo b (b+1)
  let g := fun z : ℝ × ℝ => G (f.symm z)
  have hg : Continuous g := hc.comp f.symm.continuous
  have hi : IntegrableOn g R ((volume : Measure ℝ).prod volume) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hR : (∫ z in R, g z ∂(volume : Measure ℝ).prod volume) = 0 := by
    unfold R
    rw [setIntegral_prod g hi]
    rw [← residueShift a (fun x => ∫ y in Ioo b (b+1), g (x,y))]
    simp_rw [← residueShift b (fun y => g (_,y))]
    exact h
  let μ := Measure.map e (volume : Measure ℂ)
  haveI : μ.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume f.toLinearEquiv.toAddEquiv.toAddMonoidHom
      f.continuous f.surjective f.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  have hμ : (∫ z in R, g z ∂μ) = 0 := by
    rw [Measure.isAddLeftInvariant_eq_smul μ ((volume : Measure ℝ).prod volume),
      Measure.restrict_smul,integral_smul_nnreal_measure,hR,smul_zero]
  unfold μ at hμ
  rw [setIntegral_map_equiv e g R] at hμ
  change (∫ z in residueDomain P a b, G (f.symm (f z))) = 0 at hμ
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hμ
#print axioms chainResidueDomain
end
end Q484.Height.FW
