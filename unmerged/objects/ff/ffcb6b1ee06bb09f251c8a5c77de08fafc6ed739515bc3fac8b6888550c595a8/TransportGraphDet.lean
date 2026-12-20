import Q484.CrystalFull.LiftShortAction
namespace Q484.Crystal
open KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k]
set_option maxHeartbeats 1700000

theorem transport_row_det_of_injective (L : (k × k) →ₗ[k] (k × k)) (h : Function.Injective L) :
    (traceTransportRowMatrix L).det ≠ 0 := by
  let e := LinearEquiv.ofBijective L ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  have hi : e.symm.toLinearMap.comp L = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  have ht := congrArg Matrix.det (traceTransportRowMatrix_comp e.symm.toLinearMap L)
  rw [hi,traceTransportRowMatrix_id,Matrix.det_one,Matrix.det_mul] at ht
  intro hz
  rw [hz,zero_mul] at ht
  exact one_ne_zero ht

theorem transport_graph_det_of_descent (E : WeierstrassCurve k) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (G : Module.End k (transportH1 E)) (act : transportCohomRealizes E E u G)
    (desc : ∀ ω x, pdPull u ω = D k E.toAffine.FunctionField x →
      ∃ y, ω = D k E.toAffine.FunctionField y) :
    (transportCohomMatrix E E G).det ≠ 0 := by
  apply transport_row_det_of_injective
  intro p q eq
  obtain ⟨x,hx⟩ := act p
  obtain ⟨y,hy⟩ := act q
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at eq
  rw [eq] at hx
  have h := congrArg₂ (· - ·) hx hy
  rw [sub_sub_sub_cancel_right,← map_sub,← map_sub] at h
  obtain ⟨z,hz⟩ := desc _ _ h
  exact transport_generic_unique E.toAffine p q (transportGenericForm E.toAffine p) 0 z
    (by rw [map_zero]; exact sub_self _) hz

#print axioms transport_graph_det_of_descent
end Q484.Crystal

