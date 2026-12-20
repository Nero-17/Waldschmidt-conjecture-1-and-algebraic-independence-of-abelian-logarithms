import Q484.Crystal.ExceptionNeroModeModel
import Q484.Crystal.ExceptionNeroConcrete

namespace Q484.Crystal
variable {L : Type} [Field L] [CharZero L] [Algebra L ℂ]

theorem exceptionNeroGateCastP (w₀ : L) :
    neroModeCast (neroConcreteNormalize (neroConcreteP w₀)) =
      neroConcreteNormalize (neroConcreteP (algebraMap L ℂ w₀)) := by
  funext i
  apply Prod.ext <;> fin_cases i <;>
    norm_num [neroModeCast, neroConcreteNormalize, neroConcreteP, map_ofNat]

theorem exceptionNeroGateCastQ (w₀ : L) :
    neroModeCast (neroConcreteNormalize (neroConcreteQ w₀)) =
      neroConcreteNormalize (neroConcreteQ (algebraMap L ℂ w₀)) := by
  funext i
  apply Prod.ext <;> fin_cases i <;>
    norm_num [neroModeCast, neroConcreteNormalize, neroConcreteQ, map_ofNat]

#print axioms exceptionNeroGateCastP
#print axioms exceptionNeroGateCastQ
end Q484.Crystal
