import Q484.HeightDisk.LongParam
import Q484.HeightDisk.ValueRing
import Q484.HeightDisk.LongUnits

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K]
set_option maxHeartbeats 1900000

theorem longParamValue (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W) (ht : constantCoeff T = 1)
    (hflow : derivative (X*T) = subst (X*T) (longField E W))
    (q : K) (hT : T ∈ valueRing q)
    (hF : longX W⁻¹ T E.b₂ ∈ valueRing q)
    (hY : ySeries (longX W⁻¹ T E.b₂) ∈ valueRing q) :
    let F := hValue (longX W⁻¹ T E.b₂) q
    let Y := -2 * hValue (ySeries (longX W⁻¹ T E.b₂)) q
    let t := q * hValue T q
    Y^2 = 4*F^3 - E.c₄/12*q^4*F - E.c₆/216*q^6 ∧
    t*Y = -2*q*(F-E.b₂/12*q^2)+E.a₁*t*q*(F-E.b₂/12*q^2)+E.a₃*t*q^3 := by
  let F : valueRing q := ⟨_,hF⟩
  let B : valueRing q := ⟨_,hY⟩
  let U : valueRing q := ⟨_,hT⟩
  let Z : valueRing q := ⟨_,X_mem_valueRing q⟩
  let c (a : K) : valueRing q := ⟨_,C_mem_valueRing q a⟩
  have hy : -2 * ySeries F.val = X * derivative F.val - 2 * F.val := by
    have hu : (2 : PowerSeries K) * C (2 : K)⁻¹ = 1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : K →+* PowerSeries K)
        (mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0))
    rw [ySeries]
    linear_combination X * derivative F.val * hu
  have he : (-2*B)^2 = 4*F^3 - c (E.c₄/12)*Z^4*F - c (E.c₆/216)*Z^6 := by
    apply Subtype.ext
    change (-2*ySeries F.val)^2 = 4*F.val^3 - C (E.c₄/12)*X^4*F.val - C (E.c₆/216)*X^6
    rw [hy]
    exact (longX_equation E W T hw hflow).2
  have ht' : U*(-2*B) = -2*(F-c (E.b₂/12)*Z^2) +
      c E.a₁*Z*U*(F-c (E.b₂/12)*Z^2) + c E.a₃*Z^3*U := by
    apply Subtype.ext
    change T*(-2*ySeries F.val) = -2*(F.val-C (E.b₂/12)*X^2) +
      C E.a₁*X*T*(F.val-C (E.b₂/12)*X^2) + C E.a₃*X^3*T
    rw [hy]
    exact longParam E W T hw ht hflow
  have a := congrArg (valueHom q) he
  have b := congrArg (valueHom q) ht'
  have hZ : valueHom q Z = q := valueHom_X q
  have hc (r : K) : valueHom q (c r) = r := valueHom_C q r
  simp only [map_pow,map_mul,map_neg,map_ofNat,map_sub,map_add,hZ,hc] at a b
  refine ⟨a,?_⟩
  change q * valueHom q U * (-2 * valueHom q B) =
    -2*q*(valueHom q F-E.b₂/12*q^2)+E.a₁*(q*valueHom q U)*q*(valueHom q F-E.b₂/12*q^2)+
      E.a₃*(q*valueHom q U)*q^3
  linear_combination q*b

#print axioms longParamValue
end Q484.HeightDisk

