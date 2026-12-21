import Q484.Curve.PointTrace
import Q484.Curve.ArithmeticTrace

namespace Q484.Curve

theorem rationalPointFiniteOfDescentN7 [DecidableEq DescentField]
    [Module.Finite ℤ (WeierstrassCurve.Affine.Point (descentCurve DescentField))] :
    Module.Finite ℤ (WeierstrassCurve.Affine.Point (descentCurve ℚ)) := by
  exact Module.Finite.of_injective
    (descentPointMap (algebraMap ℚ DescentField)).toIntLinearMap
    (descentPointMap_injective (algebraMap ℚ DescentField))

end Q484.Curve
