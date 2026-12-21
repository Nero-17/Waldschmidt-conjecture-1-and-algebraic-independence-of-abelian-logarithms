import Q484.Crystal.TraceChangeRational
import Q484.Crystal.TraceLinearEquiv

namespace Q484.Crystal
open WeierstrassCurve

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (D : WeierstrassCurve k) [D.IsElliptic] (v : VariableChange k)
    (Y : WeierstrassCurve k) [Y.IsElliptic] (h : v • D = Y)
    (e : D.toAffine.Point ≃+ Y.toAffine.Point)

theorem deuring72_linear (he : ∀ x, e x = traceChangeTo D v Y h x) :
    traceLinearCoords e := by
  subst Y
  refine ⟨(↑(v.u⁻¹) : k)^2, -((↑(v.u⁻¹) : k)^2 * v.r),
    (↑(v.u⁻¹) : k)^3, -((↑(v.u⁻¹) : k)^3 * v.s),
    (↑(v.u⁻¹) : k)^3 * (v.s * v.r - v.t), ?_⟩
  intro p hp
  rw [he]
  cases p with
  | zero => exact (hp rfl).elim
  | some x y hx =>
    change traceChangeX v x = _ * x + _ ∧ traceChangeY v x y = _ * y + _ * x + _
    unfold traceChangeX traceChangeY
    constructor <;> ring

theorem deuring72_linear_surjective {T : Type*} (r : T → D.toAffine.Point)
    (hr : Function.Surjective r) (he : ∀ x, e (r x) = traceChangeTo D v Y h (r x)) :
    traceLinearCoords e := by
  apply deuring72_linear D v Y h e
  intro p
  obtain ⟨x,rfl⟩ := hr p
  exact he x

end Q484.Crystal
