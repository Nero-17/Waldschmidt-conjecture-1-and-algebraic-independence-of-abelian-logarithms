import Q484.CrystalFull.LegendreShiftActual
import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.JetModelBall

namespace Q484.Katz
open WeierstrassCurve Q484.Crystal Q484.CrystalFull

theorem entry77ModelRange {L K : Type} [Field L] [NormedField K] [Algebra L K]
    [IsUltrametricDist K] (t₀ : L) (H : WeierstrassCurve (traceTransportBall K))
    (v : VariableChange L)
    (h : H.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel (algebraMap L K t₀))
    (i : Fin 5) : (traceTransportBall K).subtype (jetModelCoeffs H i) ∈ Set.range (algebraMap L K) := by
  have e : (legendreShiftModel t₀).map (algebraMap L K) = legendreShiftModel (algebraMap L K t₀) := by
    ext1 <;> simp [legendreShiftModel,WeierstrassCurve.map]
  rw [← e,map_variableChange] at h
  refine ⟨jetModelCoeffs (v • legendreShiftModel t₀) i,?_⟩
  have hi := congrArg (fun W => jetModelCoeffs W i) h.symm
  fin_cases i <;> exact hi

#print axioms entry77ModelRange
end Q484.Katz
