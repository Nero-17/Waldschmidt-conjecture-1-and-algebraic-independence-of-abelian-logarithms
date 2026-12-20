import Q484.CrystalFull.TransportGraphEdge
import Q484.CrystalFull.TransportGraphStandard
namespace Q484.Crystal
open Q484.CrystalFull KaehlerDifferential
universe u
variable {L : Type u} [Field L] [CharZero L]
set_option maxHeartbeats 2800000

theorem transport_edge_generic (E : WeierstrassCurve L) [E.IsElliptic]
    (ny : traceGenericY E.toAffine ≠ 0)
    (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    ∀ (F : Module.End L (transportSubH1 R C)),
      (∀ w, transportSubEdge R C (F w) = transportModPull pull (transportSubEdge R C w)) →
      ∀ p, transportGenericPull E.toAffine E.toAffine pull p
        ((traceTransportBasis E.toAffine).equiv.symm
          (transportStandardPull E ny F ((traceTransportBasis E.toAffine).equiv p))) := by
  intro X Y R C F h p
  let P := (traceTransportBasis E.toAffine).equiv
  let q := P.symm (transportStandardPull E ny F (P p))
  have eq := transport_standard_form E ny q
  dsimp only at eq
  have e : (traceTransportBasis E.toAffine).equiv q =
      transportStandardPull E ny F ((traceTransportBasis E.toAffine).equiv p) :=
    P.apply_symm_apply _
  rw [e,transport_graph_standard E ny F,h,transport_standard_form E ny p] at eq
  change Submodule.Quotient.mk (p := LinearMap.range (D L E.toAffine.FunctionField).toLinearMap)
      (pdPull pull (transportGenericForm E.toAffine p)) =
    Submodule.Quotient.mk (transportGenericForm E.toAffine q) at eq
  rw [Submodule.Quotient.eq] at eq
  obtain ⟨x,hx⟩ := eq
  exact ⟨x,hx.symm⟩

theorem transport_graph_generic [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (E : WeierstrassCurve L) [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (a : AddMonoid.End E.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool L) (ga : represents E T a) :
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField)
      (G : Module.End L (transportH1 E)), tracePullEval A a pull ∧
      ∀ p, transportGenericPull E.toAffine E.toAffine pull p
        ((traceTransportBasis E.toAffine).equiv.symm
          (G ((traceTransportBasis E.toAffine).equiv p))) := by
  have ny : traceGenericY E.toAffine ≠ 0 := by
    intro h
    have oy := A.oy
    rw [h,map_zero,HahnSeries.order_zero] at oy
    omega
  obtain ⟨pull,F,hp,hf⟩ := transport_graph_edge E A a T ga
  exact ⟨pull,transportStandardPull E ny F,hp,transport_edge_generic E ny pull F hf⟩

end Q484.Crystal
