import Q484.HeightDisk.LongX

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1800000

theorem rescaleX (A T : PowerSeries K) (b₂ : K) (ht : constantCoeff T = 1) :
    subst (X*T) (A + C (b₂/12)*X^2) = T^2 * longX A T b₂ := by
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (X*T) = 0 by simp)
  have hc (a : K) : substAlgHom hs (C a) = C a := (substAlgHom hs).commutes a
  have hi := PowerSeries.mul_inv_cancel T (ht.trans_ne one_ne_zero)
  rw [longX,longSeries_subst,← coe_substAlgHom hs,map_add,map_mul,map_pow,substAlgHom_X,hc]
  rw [mul_add,← mul_assoc,show T^2 * (T⁻¹*T⁻¹) = 1 by
    rw [pow_two,mul_mul_mul_comm,hi,one_mul],one_mul]
  ring

theorem rescaleDerivative (G T V F : PowerSeries K)
    (hflow : derivative (X*T) = subst (X*T) V)
    (h : subst (X*T) G = T^2 * F) :
    subst (X*T) (V * (X*derivative G - 2*G)) =
      T^3 * (X*derivative F - 2*F) := by
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (X*T) = 0 by simp)
  have hd := congrArg (fun U : PowerSeries K => derivative U) h
  change derivative (subst (X*T) G) = derivative (T^2 * F) at hd
  rw [derivative_subst hs] at hd
  rw [← coe_substAlgHom hs,map_mul,map_sub,map_mul,map_mul,map_ofNat,substAlgHom_X,
      coe_substAlgHom hs,h,← hflow]
  rw [show derivative (X*T) * (X*T*subst (X*T) (derivative G) - 2*(T^2*F)) =
      X*T*(subst (X*T) (derivative G)*derivative (X*T)) - 2*(T^2*F)*derivative (X*T) by ring,
      hd]
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,derivative_X]
  ring

theorem rescaleEquation (G T V F : PowerSeries K) (g₂ g₃ : K)
    (ht : constantCoeff T = 1)
    (hflow : derivative (X*T) = subst (X*T) V)
    (h : subst (X*T) G = T^2 * F)
    (he : (V * (X*derivative G - 2*G))^2 = 4 * G^3 - C g₂ * X^4 * G - C g₃ * X^6) :
    (X*derivative F - 2*F)^2 = 4 * F^3 - C g₂ * X^4 * F - C g₃ * X^6 := by
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (X*T) = 0 by simp)
  have hc (a : K) : substAlgHom hs (C a) = C a := (substAlgHom hs).commutes a
  have he' := congrArg (substAlgHom hs) he
  conv at he' =>
    lhs
    rw [map_pow,coe_substAlgHom hs,rescaleDerivative G T V F hflow h]
  have hsG : substAlgHom hs G = T^2 * F := by rw [coe_substAlgHom hs,h]
  simp only [map_sub,map_mul,map_pow,map_ofNat,substAlgHom_X,hc,hsG] at he'
  have ht' : T ≠ 0 := fun e => by rw [e,map_zero] at ht; exact zero_ne_one ht
  apply mul_left_cancel₀ (pow_ne_zero 6 ht')
  linear_combination he'

#print axioms rescaleEquation
end Q484.HeightDisk
