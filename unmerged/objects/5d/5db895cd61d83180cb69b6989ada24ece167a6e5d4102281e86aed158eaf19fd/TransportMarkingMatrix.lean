import Q484.CrystalFull.TransportMarkingLift
import Q484.CrystalFull.TransportChangeMatrix

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing Q484.CrystalFull
set_option maxHeartbeats 2000000

theorem transport_marking_matrix {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {B : ValuationSubring K} [DecidableEq (ResidueField B)] {F : IntermediateField ℚ K}
    (V W : WeierstrassCurve (ResidueField B)) [V.IsElliptic] [W.IsElliptic]
    (e : V.toAffine.Point ≃+ W.toAffine.Point) (he : linear_marking_over B F e) :
    let f := (residue B).comp (integralPart B.toSubring F).subtype
    let i := B.toSubring.subtype.comp (integralPart B.toSubring F).subtype
    ∃ v : VariableChange (integralPart B.toSubring F), v.map f • V = W ∧
      (∀ p : V.toAffine.Point, p ≠ 0 →
        affineCoords W.toAffine (e p) false = traceChangeX (v.map f) (affineCoords V.toAffine p false) ∧
        affineCoords W.toAffine (e p) true = traceChangeY (v.map f) (affineCoords V.toAffine p false)
          (affineCoords V.toAffine p true)) ∧
      ∀ (E : WeierstrassCurve K) [E.IsElliptic] (c d : K),
        12*c = E.b₂ → 12*d = (v.map i • E).b₂ →
        traceGauge (-d) * transportVariableMatrix E (v.map i) * traceGauge c =
          !![i v.u,0;0,i (↑v.u⁻¹)] := by
  intro f i
  obtain ⟨v,hv,hp⟩ := transport_marking_integral V W e he
  refine ⟨v,hv,hp,?_⟩
  intro E hE c d hc hd
  exact transport_change_short E (v.map i) c d hc hd

end Q484.Crystal
