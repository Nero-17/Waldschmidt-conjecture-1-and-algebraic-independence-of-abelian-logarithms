import JPackSevenIntegerDVR
import JPackSevenDVRSource
open Q484.PackSeven
namespace Q484.Main

theorem n7_finite_extension_for_n40 (model : N7DVRCorpetInput) : corpetModel :=
  n7_chart_for_n40 (n7_actual_of_dvr (by
    intro p hp L hL hzero halg hcomp hclosed M hfin
    exact n7_integer_dvr M) model)

end Q484.Main
