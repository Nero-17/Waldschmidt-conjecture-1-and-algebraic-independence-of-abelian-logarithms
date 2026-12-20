import Q484.Unnumbered.CubicAffineRankN6
import Q484.Rank.CounterModel
namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve Q484.TenBridge Q484.TangentBase CategoryTheory Module
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
theorem cubicPresentationDimN6 [DecidableEq Ω] (P : CubicPresentation) :
    finrank Ω (lieSpace (powerBaseObject P.E).variety (powerBaseObject P.E).origin) = 1 := by
  obtain ⟨C,hC⟩ := traceChartOfDim P.E
    (cubic_tangent_dimension P.E P.coordinates P.faithful P.chart)
  have he : baseOrigin Ω P.E.origin = (powerBaseObject P.E).origin := traceBaseOriginOne P.E
  calc
    _ = finrank Ω (lieSpace (ambientBase P.E.variety Ω) (baseOrigin Ω P.E.origin)) :=
      congrArg (fun x : fieldSource Ω ⟶ ambientBase P.E.variety Ω =>
        finrank Ω (lieSpace (ambientBase P.E.variety Ω) x)) he.symm
    _ = 1 := by rw [(baseCoordinates Ω C hC).finrank_eq, Module.finrank_pi, Fintype.card_fin]
#print axioms cubicPresentationDimN6
end Q484.Unnumbered
