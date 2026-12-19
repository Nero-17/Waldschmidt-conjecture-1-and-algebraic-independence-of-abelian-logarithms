import Q484.HeightFull.ActualPolarLawVVVOrigin

open AlgebraicGeometry Q484.Geometry

namespace Q484.HeightFull

theorem h23OriginIrreducible {K : Type} [Field K] (C : AbelianVariety K) :
    IrreducibleSpace C.variety.left := by
  haveI : IsIntegral C.variety.left := Q484.Projection.abelian_integral C
  infer_instance

#print axioms h23OriginIrreducible
end Q484.HeightFull
