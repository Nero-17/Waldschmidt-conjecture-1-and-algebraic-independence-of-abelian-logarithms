import Q484.SingleCrystal.ChainResidueCoord
namespace Q484.Height.FW
open MeasureTheory Set
noncomputable section
def residueDomain (P : Periods) (a b : ℝ) : Set ℂ :=
  (residueCoord P) ⁻¹' (Ioo a (a+1) ×ˢ Ioo b (b+1))
#check Measure.isAddHaarMeasure_map
#check Measure.addHaarMeasure_unique
#check Measure.addHaarMeasure_unique_smul
#check Measure.addHaarMeasure_unique_of_regular
#check Measure.map_addHaar
#check setIntegral_map_equiv
#check setIntegral_prod
#check integral_prod
#check Measure.prod_restrict
#check intervalIntegral.integral_comp_add_left
#check integral_Ioc_eq_integral_Ioo
#check Measure.map_add_left_eq_self
#check ContinuousLinearEquiv.toMeasurableEquiv
#check setIntegral_smul_measure
#check Continuous.integrableOn_Icc
#check ContinuousOn.integrableOn_compact
#check Measure.IsAddHaarMeasure
#check Measure.isAddHaarMeasure_map_of_surjective
#check Measure.addHaarMeasure_unique
end
end Q484.Height.FW
