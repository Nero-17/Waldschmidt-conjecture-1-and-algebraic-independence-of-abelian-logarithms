import Q484.Crystal.ExceptionNeroSpecialN7Model
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1600000
variable {L : Type} [Field L] (W : WeierstrassCurve L) [W.IsElliptic] (v : VariableChange L)
private theorem specialN7ActualBijective : Function.Bijective (traceChangePoint W v) := by
  have hk := (v.u⁻¹).ne_zero
  constructor
  · intro P Q e
    cases P <;> cases Q <;> simp only [traceChangePoint, Point.some.injEq] at e ⊢
    all_goals try contradiction
    rcases e with ⟨hx,hy⟩
    unfold traceChangeX at hx
    unfold traceChangeY at hy
    have h := mul_left_cancel₀ (pow_ne_zero 2 hk) hx
    have g := mul_left_cancel₀ (pow_ne_zero 3 hk) hy
    constructor
    · linear_combination h
    · linear_combination g + v.s * h
  · intro P
    cases P with
    | zero => exact ⟨.zero,rfl⟩
    | some x y h =>
      let X := x / (↑(v.u⁻¹) : L)^2 + v.r
      let Y := y / (↑(v.u⁻¹) : L)^3 + v.s * (X - v.r) + v.t
      have ex : traceChangeX v X = x := by
        unfold traceChangeX X
        rw [add_sub_cancel_right, mul_div_cancel₀ _ (pow_ne_zero 2 hk)]
      have ey : traceChangeY v X Y = y := by
        unfold traceChangeY Y
        rw [add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right,
          mul_div_cancel₀ _ (pow_ne_zero 3 hk)]
      have hxy := (trace_change_iff W v X Y).mp (by rw [ex,ey]; exact h)
      exact ⟨.some X Y hxy, by simp only [traceChangePoint, ex, ey]⟩

variable [DecidableEq L] [IsAlgClosed L] [Infinite L]


theorem specialN7Actual (D : WeierstrassCurve L) [D.IsElliptic] (h : v • W = D) :
    ∃ e : W.toAffine.Point ≃+ D.toAffine.Point,
      e.toAddMonoidHom = traceChangeTo W v D h ∧
      TraceRationalMap e.toAddMonoidHom ∧ TraceRationalMap e.symm.toAddMonoidHom := by
  subst D
  let e : W.toAffine.Point ≃+ (v • W).toAffine.Point :=
    { Equiv.ofBijective _ (specialN7ActualBijective W v) with
      map_add' := trace_change_add W v }
  let k : L := ↑(v.u⁻¹)
  have hk : k ≠ 0 := (v.u⁻¹).ne_zero
  have he : e.toAddMonoidHom = traceChangeTo W v (v • W) rfl := by
    apply AddMonoidHom.ext
    intro x
    rfl
  refine ⟨e,he,he.symm ▸ trace_change_to_rational W v (v • W) rfl,?_⟩
  apply specialN7LinearRational
  · refine ⟨(k^2)⁻¹,v.r,(k^3)⁻¹,v.s*(k^2)⁻¹,v.t,?_⟩
    intro q hq
    obtain ⟨p,rfl⟩ := e.surjective q
    rw [e.symm_apply_apply]
    cases p with
    | zero => exact False.elim (hq rfl)
    | some x y h =>
      change x = (k^2)⁻¹ * traceChangeX v x + v.r ∧
        y = (k^3)⁻¹ * traceChangeY v x y + v.s*(k^2)⁻¹ * traceChangeX v x + v.t
      change x = (k^2)⁻¹ * (k^2*(x-v.r)) + v.r ∧
        y = (k^3)⁻¹ * (k^3*(y-v.s*(x-v.r)-v.t)) + v.s*(k^2)⁻¹ * (k^2*(x-v.r)) + v.t
      rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hk), inv_mul_cancel_left₀ (pow_ne_zero 3 hk),
        mul_assoc v.s, inv_mul_cancel_left₀ (pow_ne_zero 2 hk)]
      constructor <;> ring

end
end Q484.Crystal.NeroFirstCopy