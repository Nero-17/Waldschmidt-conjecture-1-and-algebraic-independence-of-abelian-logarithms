import Q484.Height.BernardiChartQ
import Q484.HeightDisk.LongEquation

namespace Q484.HeightFull
open Q484.HeightDisk Q484.Height Q484.Signed PowerSeries
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 320000

private theorem chartEq (E : WeierstrassCurve ℚ) {R : PowerSeries ℚ}
    (d : SigmaFormalChart E R) :
    let A := 1 + X^2*R
    (X * derivative A - 2*A)^2 = 4*A^3 + 4*C E.a₂*X^2*A^2 +
      4*C E.a₄*X^4*A + 4*C E.a₆*X^6 := by
  intro A
  have hw : d.w ≠ 0 := by
    intro hz
    have hc := d.coordinate
    rw [hz,mul_zero] at hc
    have ht := (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    have h := d.tangent
    simp [hz,ht] at h
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  have det : derivative d.t * d.w - d.t * derivative d.w = -2*d.w := by
    rw [d.tangent,dw]
    linear_combination 3 * d.equation
  have hc : A * d.w = X^2*d.t := d.coordinate
  have hd : (X * derivative A - 2*A)*d.w = -2*X^3 := by
    have he := congrArg (fun a : PowerSeries ℚ => derivative a) hc
    change derivative (A*d.w) = derivative (X^2*d.t) at he
    rw [Derivation.leibniz, Derivation.leibniz, show derivative (X^2 : PowerSeries ℚ) = 2*X by
      rw [pow_two, Derivation.leibniz, derivative_X, smul_eq_mul]; ring] at he
    simp only [smul_eq_mul] at he
    apply mul_right_cancel₀ hw
    linear_combination X*d.w*he - (X*derivative d.w + 2*d.w)*hc + X^3*det
  apply mul_right_cancel₀ (pow_ne_zero 3 hw)
  calc
    _ = ((X * derivative A - 2*A)*d.w)^2*d.w := by ring
    _ = 4*(A*d.w)^3 + 4*C E.a₂*X^2*(A*d.w)^2*d.w +
        4*C E.a₄*X^4*(A*d.w)*d.w^2 + 4*C E.a₆*X^6*d.w^3 := by
      rw [hd,hc]
      linear_combination 4*X^6*d.equation
    _ = _ := by ring

private theorem shiftedEq (W : WeierstrassCurve.Affine ℤ) {R : PowerSeries ℚ}
    (d : SigmaFormalChart (bernardiCurve W) R) :
    let B := 1 + X^2*(R + C ((W.b₂ : ℚ)/12))
    (X * derivative B - 2*B)^2 = 4*B^3 - C ((W.c₄ : ℚ)/12)*X^4*B -
      C ((W.c₆ : ℚ)/216)*X^6 := by
  intro B
  let A := 1 + X^2*R
  let u := (W.b₂ : ℚ)/12
  have hb : B = A + C u * X^2 := by unfold B A u; ring
  have hd : X * derivative B - 2*B = X * derivative A - 2*A := by
    rw [hb,map_add,Derivation.leibniz,derivative_C,pow_two,Derivation.leibniz,derivative_X]
    simp only [smul_eq_mul]
    ring
  have e : (X * derivative A - 2*A)^2 = 4*A^3 + 4*C ((W.b₂ : ℚ)/4)*X^2*A^2 +
      4*C ((W.b₄ : ℚ)/2)*X^4*A + 4*C ((W.b₆ : ℚ)/4)*X^6 := by
    have hh := chartEq (bernardiCurve W) d
    dsimp only [bernardiCurve] at hh
    exact hh
  have e₂ : (W.c₄ : ℚ)/12 = 12*u^2 - 4*((W.b₄ : ℚ)/2) := by
    unfold u WeierstrassCurve.c₄
    push_cast
    ring
  have e₃ : (W.c₆ : ℚ)/216 = -8*u^3 + 4*u*((W.b₄ : ℚ)/2) - 4*((W.b₆ : ℚ)/4) := by
    unfold u WeierstrassCurve.c₆
    push_cast
    ring
  rw [hd,e,hb,e₂,e₃,show (W.b₂ : ℚ)/4 = 3*u by unfold u; ring]
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
  ring

theorem markedOrbitLongX (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (U T : PowerSeries ℚ_[p])
    (hw : LongWEquation (W.map (Int.castRingHom ℚ_[p])) U)
    (hflow : derivative (X*T) = subst (X*T) (longField (W.map (Int.castRingHom ℚ_[p])) U)) :
    longX U⁻¹ T (W.map (Int.castRingHom ℚ_[p])).b₂ =
      1 + X^2 * (PowerSeries.map (algebraMap ℚ ℚ_[p]) R + C ((W.b₂ : ℚ_[p])/12)) := by
  have h := longX_equation_map (algebraMap ℚ ℚ_[p]) ((W.c₄ : ℚ)/12) ((W.c₆ : ℚ)/216)
    (1 + X^2*(R + C ((W.b₂ : ℚ)/12))) _ U T hw hflow
    (by rw [WeierstrassCurve.map_c₄,map_div₀,map_intCast,map_ofNat]; rfl)
    (by rw [WeierstrassCurve.map_c₆,map_div₀,map_intCast,map_ofNat]; rfl)
    (by simp) (shiftedEq W d)
  rw [← h,map_add,map_one,map_mul,map_pow,map_X,map_add,map_C,map_div₀,map_intCast,map_ofNat]

#print axioms markedOrbitLongX
end Q484.HeightFull


