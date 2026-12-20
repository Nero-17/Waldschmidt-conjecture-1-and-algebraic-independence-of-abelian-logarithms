import Q484.CrystalFull.TransportCohomSquare
import Q484.CrystalFull.TransportChangeGeneric

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {k : Type u} [Field k] [CharZero k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
set_option maxHeartbeats 2600000

theorem transport_marking_realizes (D Y : WeierstrassCurve k) [D.IsElliptic] [Y.IsElliptic]
    [DecidableEq D.toAffine.FunctionField] (A : TraceAtlas D.toAffine)
    (e : D.toAffine.Point ≃+ Y.toAffine.Point) (he : traceLinearCoords e)
    (f : Y.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
    (hf : tracePullEval A e.toAddMonoidHom f) :
    ∃ (v : VariableChange k) (F : transportH1 Y →ₗ[k] transportH1 D),
      v • D = Y ∧ transportCohomRealizes Y D f F ∧
      (∀ p : D.toAffine.Point, p ≠ 0 →
        affineCoords Y.toAffine (e p) false = traceChangeX v (affineCoords D.toAffine p false) ∧
        affineCoords Y.toAffine (e p) true = traceChangeY v (affineCoords D.toAffine p false)
          (affineCoords D.toAffine p true)) ∧
      ∀ p : k × k, F ((traceTransportBasis Y.toAffine).equiv p) =
        (traceTransportBasis D.toAffine).equiv
          (p.1 * ↑v.u + p.2 * ↑v.u⁻¹ * v.r, p.2 * ↑v.u⁻¹) := by
  obtain ⟨a,b,c,d,t,h⟩ := he
  obtain ⟨na,nc,_⟩ := transport_marking_scale D Y e a b c d t h
  obtain ⟨v,eq,hv⟩ := transport_marking_lift (RingHom.id k) D Y e a b c d t
    (isUnit_iff_ne_zero.mpr na) (isUnit_iff_ne_zero.mpr nc) h
  subst Y
  let m := v.map (RingHom.id k)
  exact ⟨m,transportVariablePull D m,rfl,transport_change_generic D m A e hv f hf,
    hv,transport_change_coordinates D m⟩

end Q484.Crystal
