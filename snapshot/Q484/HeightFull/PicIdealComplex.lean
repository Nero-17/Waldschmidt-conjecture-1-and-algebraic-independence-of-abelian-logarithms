import Q484.SingleCrystal.WindowTorusPoints
import Q484.HeightFull.TorusChange
import Q484.HeightFull.PicGeoFiber

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem picIdealComplex (K : Type) [Field K] [Algebra K ℂ] (l : ℂˣ) :
    (Q484.JointCrystal.WindowTorus.pointEquiv K Unit _
      (unitPoint K ℂ Unit (fun _ => Additive.ofMul l)) ()).val =
      picGeoComplexRing.symm (l : ℂ) := by
  exact congrArg Units.val
    (Q484.JointCrystal.WindowTorus.affine K Unit ℂ (fun _ => l) ())

#print axioms picIdealComplex
end Q484.HeightFull
