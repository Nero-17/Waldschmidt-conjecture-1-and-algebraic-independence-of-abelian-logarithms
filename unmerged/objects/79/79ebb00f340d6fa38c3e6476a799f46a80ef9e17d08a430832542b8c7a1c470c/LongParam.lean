import Q484.HeightDisk.LongEquation

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1300000

theorem longParam (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W) (ht : constantCoeff T = 1)
    (hflow : derivative (X*T) = subst (X*T) (longField E W)) :
    let F := longX W⁻¹ T E.b₂
    let A := F - C (E.b₂/12) * X^2
    T * (X * derivative F - 2 * F) =
      -2 * A + C E.a₁ * X * T * A + C E.a₃ * X^3 * T := by
  intro F A
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (X*T) = 0 by simp)
  have hc (a : K) : substAlgHom hs (C a) = C a := (substAlgHom hs).commutes a
  have h := rescaleX W⁻¹ T E.b₂ ht
  have hd := rescaleDerivative _ _ _ _ hflow h
  rw [shiftedDerivative,longInverseDiff E W hw,← coe_substAlgHom hs] at hd
  rw [← coe_substAlgHom hs,map_add,map_mul,hc,map_pow,substAlgHom_X] at h
  simp only [map_add,map_mul,map_neg,map_ofNat,map_pow,hc,substAlgHom_X] at hd
  have hn : T ≠ 0 := fun e => by rw [e,map_zero] at ht; exact zero_ne_one ht
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  unfold A F
  linear_combination -hd + (-2+C E.a₁*X*T)*h

#print axioms longParam
end Q484.HeightDisk
