import Q484.Crystal.TraceChangePoint
import Q484.HeightFull.MarkedCurvePoints
import Q484.HeightFull.LongDivisionLabel
namespace Q484.HeightFull
open Q484.Crystal Q484.HeightDisk WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharZero K]
set_option maxHeartbeats 1500000
def shortScale (a : Kˣ) : VariableChange K := ⟨a⁻¹,0,0,0⟩

theorem shortScaleAdd (W : WeierstrassCurve K) [W.IsElliptic] (a : Kˣ)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (P Q : W.toAffine.Point) :
    traceChangePoint W (shortScale a) (P+Q) =
      traceChangePoint W (shortScale a) P + traceChangePoint W (shortScale a) Q := by

  cases P with
  | zero => simp [traceChangePoint,show (Point.zero : W.toAffine.Point) = 0 by rfl]; rfl
  | some x y h =>
    cases Q with
    | zero => simp [traceChangePoint,show (Point.zero : W.toAffine.Point) = 0 by rfl]; rfl
    | some u w k =>
      let v := shortScale a
      let E := v • W
      have e1 : E.a₁ = 0 := by simp [E,v,shortScale,variableChange_def,h1]
      have e2 : E.a₂ = 0 := by simp [E,v,shortScale,variableChange_def,h2]
      have e3 : E.a₃ = 0 := by simp [E,v,shortScale,variableChange_def,h3]
      have e4 : E.a₄ = (a:K)^4*W.a₄ := by simp [E,v,shortScale,variableChange_def]
      have tx (x : K) : traceChangeX v x = (a:K)^2*x := by simp [traceChangeX,v,shortScale]
      have ty (x y : K) : traceChangeY v x y = (a:K)^3*y := by simp [traceChangeY,v,shortScale]
      have eq : traceChangeX v x = traceChangeX v u ↔ x=u := by rw [tx,tx,mul_right_inj' (pow_ne_zero 2 a.ne_zero)]
      have neg : traceChangeY v x y = E.toAffine.negY (traceChangeX v u) (traceChangeY v u w) ↔ y=W.toAffine.negY u w := by
        simp only [ty,negY,toAffine,e1,e3,h1,h3,zero_mul,sub_zero,← mul_neg,mul_right_inj' (pow_ne_zero 3 a.ne_zero)]
      by_cases hn : x=u ∧ y=W.toAffine.negY u w
      · rw [Point.add_of_Y_eq hn.1 hn.2]
        exact (Point.add_of_Y_eq (h₁ := (trace_change_iff W v x y).mpr h)
          (h₂ := (trace_change_iff W v u w).mpr k) (eq.mpr hn.1) (neg.mpr hn.2)).symm
      have hn' : ¬(traceChangeX v x=traceChangeX v u ∧ traceChangeY v x y = E.toAffine.negY (traceChangeX v u) (traceChangeY v u w)) :=
        fun e => hn ⟨eq.mp e.1,neg.mp e.2⟩
      have hs : E.toAffine.slope (traceChangeX v x) (traceChangeX v u) (traceChangeY v x y) (traceChangeY v u w) =
          (a:K)*W.toAffine.slope x u y w := by
        have ha := a.ne_zero
        by_cases hx : x=u
        · have hy : y ≠ W.toAffine.negY u w := fun t => hn ⟨hx,t⟩
          rw [slope_of_Y_ne (eq.mpr hx) (mt neg.mp hy),slope_of_Y_ne hx hy]
          simp only [tx,ty,negY,toAffine,e1,e2,e3,e4,h1,h2,h3,zero_mul,mul_zero,add_zero,sub_zero,sub_neg_eq_add]
          rw [← mul_add,show (3:K)*((a:K)^2*x)^2+(a:K)^4*W.a₄=(a:K)^4*(3*x^2+W.a₄) by ring]
          rw [mul_div_mul_comm]
          field_simp
        · rw [slope_of_X_ne (mt eq.mp hx),slope_of_X_ne hx,tx,tx,ty,ty,← mul_sub,← mul_sub,mul_div_mul_comm]
          field_simp
      rw [Point.add_some hn]
      simp only [traceChangePoint]
      rw [Point.add_some hn',Point.some.injEq,hs]
      have tx' := tx
      have ty' := ty
      unfold v at tx' ty'
      have h1' := e1
      have h2' := e2
      have h3' := e3
      unfold E v at h1' h2' h3'
      simp only [tx',ty',h1',h2',h3',addY,negY,negAddY,addX,tx,ty,toAffine,e1,e2,e3,h1,h2,h3]
      constructor <;> ring
end
end Q484.HeightFull

