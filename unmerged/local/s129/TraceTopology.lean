import Q484.Curve.LocalEllipticRank

namespace Q484.Curve
open Q484.Geometry Module
open scoped CategoryTheory.MonObj

local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

theorem traceRankFromLocalEllipticLattices
    [DecidableEq DescentField] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (E : AbelianVariety ℚ) (chart : E.parameters (Fin 1)) (good : E.goodParameters chart)
    (e₅ : E.pointsOver DescentCompletion ≃+ L) (e₁ : E.pointsOver ℚ_[2] ≃+ C) :
    finrank ℤ G = finrank ℤ B + 2 ∧ pointKernelRank (X := G) (Y := B) globalPointTrace = 2 := by
  obtain ⟨⟨l, il, fl⟩, ⟨c, ic, fc⟩⟩ := localEllipticLattices E chart good e₅ e₁
  exact index_trace_rank l il fl c ic fc

end Q484.Curve
