import Q484.Crystal.RealVeluVariable23
import Q484.Crystal.TraceChangePoint

namespace Q484.Crystal.NeroFirstCopy
open Q484.Crystal WeierstrassCurve
set_option maxHeartbeats 1800000

theorem firstDeuringRealVeluVariableLaw23 {k : Type} [Field k]
    (a b c d e S T : k) (ha : a ≠ 0) (hc : c ≠ 0) (rel : c ^ 2 = a ^ 3) :
    ∃ v : VariableChange k, (v.u : k) = c / a ∧
      ∀ (W : WeierstrassCurve k) (x y X Y : k),
      X = a*x+b-S → Y = c*y+d*x+e-T →
      traceChangeX v X = x ∧ traceChangeY v X Y = y ∧
      (W.toAffine.Equation X Y ↔ (v • W).toAffine.Equation x y) := by
  obtain ⟨v, hu, _, _, _, coords⟩ :=
    firstDeuringRealVeluVariable23 a b c d (e-T) S ha hc rel
  refine ⟨v, hu, ?_⟩
  intro W x y X Y hx hy
  obtain ⟨hX,hY⟩ := coords x y
  have ex : X = (v.u : k)^2*x + v.r := by rw [hX,hx]; ring
  have ey : Y = (v.u : k)^3*y + (v.u : k)^2*v.s*x + v.t := by rw [hY,hy]; ring
  have tx : traceChangeX v X = x := by
    change (↑(v.u⁻¹) : k)^2 * (X - v.r) = x
    rw [ex,add_sub_cancel_right,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]
  have ty : traceChangeY v X Y = y := by
    change (↑(v.u⁻¹) : k)^3 * (Y - v.s*(X-v.r) - v.t) = y
    have h : Y - v.s*(X-v.r) - v.t = (v.u : k)^3*y := by rw [ex,ey]; ring
    rw [h,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]
  refine ⟨tx,ty,?_⟩
  rw [← tx,← ty]
  simp only [Affine.equation_iff, traceChangeX, traceChangeY, variableChange_def,
    WeierstrassCurve.toAffine]
  constructor
  · intro h
    linear_combination (↑(v.u⁻¹) : k)^6 * h
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 6 (v.u⁻¹).ne_zero)
    linear_combination h

#print axioms firstDeuringRealVeluVariableLaw23
end Q484.Crystal.NeroFirstCopy
