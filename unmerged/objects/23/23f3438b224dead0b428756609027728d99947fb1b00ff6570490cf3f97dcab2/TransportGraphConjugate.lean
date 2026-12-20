import Q484.CrystalFull.TransportMarkingRealizes
import Q484.CrystalFull.TransportGraphRealizes
import Q484.CrystalFull.LiftFunctionField

namespace Q484.Crystal
open WeierstrassCurve Q484.CrystalFull
universe u
variable {k : Type u} [Field k] [CharZero k]
set_option maxHeartbeats 2500000

theorem transport_marking_bijective (D Y : WeierstrassCurve k) [D.IsElliptic] [Y.IsElliptic]
    (v : VariableChange k) (F : transportH1 Y →ₗ[k] transportH1 D)
    (hf : ∀ p : k × k, F ((traceTransportBasis Y.toAffine).equiv p) =
        (traceTransportBasis D.toAffine).equiv
          (p.1 * ↑v.u + p.2 * ↑v.u⁻¹ * v.r, p.2 * ↑v.u⁻¹)) :
    Function.Bijective F := by
  let P := (traceTransportBasis D.toAffine).equiv
  let Q := (traceTransportBasis Y.toAffine).equiv
  let g := fun w : transportH1 D =>
    Q (((P.symm w).1 - (P.symm w).2 * v.r) * ↑v.u⁻¹, (P.symm w).2 * ↑v.u)
  have h₁ (a : k) : a * ↑v.u * ↑v.u⁻¹ = a := by rw [mul_assoc,Units.mul_inv,mul_one]
  have h₂ (a : k) : a * ↑v.u⁻¹ * ↑v.u = a := by rw [mul_assoc,Units.inv_mul,mul_one]
  have left : Function.LeftInverse g F := by
    intro w
    obtain ⟨p,rfl⟩ := Q.surjective w
    change g (F ((traceTransportBasis Y.toAffine).equiv p)) = _
    rw [hf]
    simp only [g,P,LinearEquiv.symm_apply_apply,add_sub_cancel_right,h₁,h₂,Prod.mk.eta]
  have right : Function.RightInverse g F := by
    intro w
    obtain ⟨p,rfl⟩ := P.surjective w
    simp only [g,Q,LinearEquiv.symm_apply_apply,hf,h₁,h₂,sub_add_cancel,Prod.mk.eta]
    <;> rfl
  exact ⟨left.injective,right.surjective⟩

theorem transport_graph_conjugate [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (D Y : WeierstrassCurve k) [D.IsElliptic] [Y.IsElliptic]
    [DecidableEq D.toAffine.FunctionField] [DecidableEq Y.toAffine.FunctionField]
    (A : TraceAtlas D.toAffine) (B : TraceAtlas Y.toAffine)
    (e : D.toAffine.Point ≃+ Y.toAffine.Point) (he : traceLinearCoords e)
    (a : AddMonoid.End D.toAffine.Point) (b : AddMonoid.End Y.toAffine.Point)
    (T U : Bool × Bool → MvPolynomial Bool k)
    (ga : represents D T a) (gb : represents Y U b) (comm : ∀ x, e (a x) = b (e x)) :
    ∃ (f : Y.toAffine.FunctionField ≃ₐ[k] D.toAffine.FunctionField)
      (u : D.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
      (v : Y.toAffine.FunctionField →ₐ[k] Y.toAffine.FunctionField)
      (m : VariableChange k) (M : transportH1 Y ≃ₗ[k] transportH1 D)
      (G : Module.End k (transportH1 D)) (H : Module.End k (transportH1 Y)),
      tracePullEval A e.toAddMonoidHom f.toAlgHom ∧ tracePullEval A a u ∧ tracePullEval B b v ∧
      transportCohomRealizes D D u G ∧ transportCohomRealizes Y Y v H ∧
      transportCohomRealizes Y D f.toAlgHom M.toLinearMap ∧ m • D = Y ∧
      (∀ p : D.toAffine.Point, p ≠ 0 →
        affineCoords Y.toAffine (e p) false = traceChangeX m (affineCoords D.toAffine p false) ∧
        affineCoords Y.toAffine (e p) true = traceChangeY m (affineCoords D.toAffine p false)
          (affineCoords D.toAffine p true)) ∧
      (∀ p : k × k, M ((traceTransportBasis Y.toAffine).equiv p) =
        (traceTransportBasis D.toAffine).equiv
          (p.1 * ↑m.u + p.2 * ↑m.u⁻¹ * m.r, p.2 * ↑m.u⁻¹)) ∧
      ∀ w, G w = M (H (M.symm w)) := by
  obtain ⟨f,u,v,hf,_,hu,hv,eq⟩ := marking_on_function_fields D Y A B e he a b T U ga gb comm
  obtain ⟨G,hG,_⟩ := transport_graph_realizes D A a T ga u hu
  obtain ⟨H,hH,_⟩ := transport_graph_realizes Y B b U gb v hv
  obtain ⟨m,F,hm,hF,hp,hc⟩ := transport_marking_realizes D Y A e he f.toAlgHom hf
  let M := LinearEquiv.ofBijective F (transport_marking_bijective D Y m F hc)
  have sq := transport_cohom_square Y D eq hF hH hG
  refine ⟨f,u,v,m,M,G,H,hf,hu,hv,hG,hH,hF,hm,hp,hc,fun w => ?_⟩
  have h : G (M (M.symm w)) = M (H (M.symm w)) := LinearMap.congr_fun sq (M.symm w)
  rw [M.apply_symm_apply] at h
  exact h

end Q484.Crystal
