import Q484.Unnumbered.CubicPresentationDimN6
import Q484.Local.SmoothDimension

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve Q484.TenBridge Q484.TangentBase CategoryTheory Module
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

theorem omegaKrullDimN6 [DecidableEq Ω] (P : CubicPresentation) :
    topologicalKrullDim (powerBaseObject P.E).variety.left ≤ 1 := by
  simpa only [cubicPresentationDimN6 P, Nat.cast_one] using
    Q484.Local.smoothDimension (powerBaseObject P.E)

#print axioms omegaKrullDimN6
end Q484.Unnumbered
