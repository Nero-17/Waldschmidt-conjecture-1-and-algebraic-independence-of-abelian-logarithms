import Q484.CrystalFull.LegendreShiftActual
import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.JetModelBall

namespace Q484.Katz
open WeierstrassCurve Q484.Crystal Q484.CrystalFull IsLocalRing
variable {F K : Type} [Field F] [NormedField K] [IsUltrametricDist K]

theorem entry77SharedLegendre [Algebra F K] (t₀ : F)
    (H : WeierstrassCurve (traceTransportBall K)) (v : VariableChange F)
    (h : H.map (traceTransportBall K).subtype = v.map (algebraMap F K) • legendreShiftModel (algebraMap F K t₀)) :
    H.map (traceTransportBall K).subtype = (v • legendreShiftModel t₀).map (algebraMap F K) := by
  have e : (legendreShiftModel t₀).map (algebraMap F K) = legendreShiftModel (algebraMap F K t₀) := by
    ext1 <;> simp [legendreShiftModel,WeierstrassCurve.map]
  rw [← e,map_variableChange] at h
  exact h

theorem entry77SharedModels {X : Type*} (φ : F →+* K)
    (E₀ : WeierstrassCurve F) (E : X → WeierstrassCurve F)
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (H' : X → WeierstrassCurve (traceTransportBall K))
    (a : H.map (traceTransportBall K).subtype = E₀.map φ)
    (b : ∀ t, (H' t).map (traceTransportBall K).subtype = (E t).map φ)
    (res : ∀ t, (H' t).map (residue _) = H.map (residue _)) :
    ‖φ E₀.Δ‖ = 1 ∧
    (∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1) ∧
    (∀ t k, ‖φ (jetModelCoeffs (E t) k) - φ (jetModelCoeffs E₀ k)‖ < 1) ∧
    (∀ j, (traceTransportBall K).subtype (jetModelCoeffs H j) = φ (jetModelCoeffs E₀ j)) ∧
    (∀ t j, (traceTransportBall K).subtype (jetModelCoeffs (H' t) j) = φ (jetModelCoeffs (E t) j)) := by
  have first (j : Fin 5) : (traceTransportBall K).subtype (jetModelCoeffs H j) = φ (jetModelCoeffs E₀ j) := by
    have h := congrArg (fun W => jetModelCoeffs W j) a
    fin_cases j <;> exact h
  have last (t : X) (j : Fin 5) : (traceTransportBall K).subtype (jetModelCoeffs (H' t) j) = φ (jetModelCoeffs (E t) j) := by
    have h := congrArg (fun W => jetModelCoeffs W j) (b t)
    fin_cases j <;> exact h
  refine ⟨?_,?_,?_,first,last⟩
  · rw [← WeierstrassCurve.map_Δ,← a,WeierstrassCurve.map_Δ]
    exact (jetModelBall_isUnit_iff H.Δ).mp H.isUnit_Δ
  · intro j
    rw [← first]
    exact (jetModelCoeffs H j).property
  · intro t j
    rw [← last,← first]
    apply (jetModelBall_residue_eq_iff (jetModelCoeffs (H' t) j) (jetModelCoeffs H j)).mp
    have h := congrArg (fun W => jetModelCoeffs W j) (res t)
    fin_cases j <;> exact h

#print axioms entry77SharedModels
#print axioms entry77SharedLegendre
end Q484.Katz
