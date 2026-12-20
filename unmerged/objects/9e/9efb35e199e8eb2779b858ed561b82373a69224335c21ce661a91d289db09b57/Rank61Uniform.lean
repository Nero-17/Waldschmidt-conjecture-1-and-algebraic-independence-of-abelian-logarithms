import Q484.HeightFull.ChosenSignedFourActualScaled
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.Crystal
open scoped Classical
set_option maxHeartbeats 4200000
/-- 6.1后两量词的统一入口。D和所有ρ由stage_four_signed_actual_scaled显式保留。--/
theorem rank61Uniform := stage_four_signed_actual_scaled
#print axioms rank61Uniform
end Q484.HeightFull
