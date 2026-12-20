import Q484.Crystal.TraceTransportIntegralOrbit
import Q484.CrystalFull.TransportActualFiber
import Q484.CrystalFull.TransportVerticalModel
namespace Q484.Crystal
open Q484.CrystalFull WeierstrassCurve IsLocalRing
variable {S k K : Type*} [CommRing S] [Field k]
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem transport_vertical_universal (ρ : S →+* k) [IsLocalHom ρ]
    (E : WeierstrassCurve k) [E.IsElliptic] (J : WeierstrassCurve S) (h : J.map ρ = E) :
    J.IsElliptic ∧ (jetModelUniversal J).IsElliptic ∧
    (jetModelUniversal J).map (ρ.comp MvPowerSeries.constantCoeff) = E := by
  haveI : J.IsElliptic := by
    constructor
    apply isUnit_of_map_unit ρ
    rw [← WeierstrassCurve.map_Δ,h]
    exact E.isUnit_Δ
  refine ⟨inferInstance,inferInstance,?_⟩
  exact (congrArg (fun B : WeierstrassCurve S => B.map ρ) (jetModelUniversal_zero J)).trans h

theorem transport_vertical_lift_five (ρ : S →+* k) [IsLocalHom ρ]
    (sur : Function.Surjective ρ) (E : WeierstrassCurve k) [E.IsElliptic] (c : k) :
    ∃ J : WeierstrassCurve S, J.map ρ = transportVertical c • E ∧
      J.IsElliptic ∧ (jetModelUniversal J).IsElliptic ∧
      (jetModelUniversal J).map (ρ.comp MvPowerSeries.constantCoeff) = transportVertical c • E := by
  let D := transportVertical c • E
  obtain ⟨a,h₁⟩ := sur D.a₁
  obtain ⟨b,h₂⟩ := sur D.a₂
  obtain ⟨d,h₃⟩ := sur D.a₃
  obtain ⟨e,h₄⟩ := sur D.a₄
  obtain ⟨g,h₆⟩ := sur D.a₆
  let J : WeierstrassCurve S := ⟨a,b,d,e,g⟩
  have h : J.map ρ = D := by
    rw [WeierstrassCurve.ext_iff]
    exact ⟨h₁,h₂,h₃,h₄,h₆⟩
  exact ⟨J,h,transport_vertical_universal ρ D J h⟩

theorem transport_vertical_origin_ball (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (J : WeierstrassCurve S) :
    let W := (jetModelUniversal J).map (traceIntegralConstant f hf)
    W = J.map (f.codRestrict (traceTransportBall K) hf) ∧
    W.map (residue _) =
      J.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)) := by
  intro W
  have e : W = J.map (f.codRestrict (traceTransportBall K) hf) := by
    exact congrArg (fun B : WeierstrassCurve S => B.map (f.codRestrict (traceTransportBall K) hf))
      (jetModelUniversal_zero J)
  exact ⟨e,by rw [e]; rfl⟩
#print axioms transport_vertical_lift_five
#print axioms transport_vertical_origin_ball
end Q484.Crystal

