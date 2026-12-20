import Q484.HeightFull.NormalizedXUnique
namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [Field K] [CharZero K]
set_option maxHeartbeats 1600000

private theorem weightedNormalize (a g₂ g₃ : K) (A B : PowerSeries K)
    (hd : X*derivative A-2*A=C a*B)
    (he : B^2=4*A^3-C g₂*X^4*A-C g₃*X^6) :
    let F := C a^2*A
    (X*derivative F-2*F)^2 =
      4*F^3-C (g₂*a^4)*X^4*F-C (g₃*a^6)*X^6 := by
  intro F
  have hf : X*derivative F-2*F = C a^3*B := by
    unfold F
    simp only [pow_two,Derivation.leibniz,smul_eq_mul,derivative_C]
    linear_combination (C a)^2*hd
  rw [hf,mul_pow,he,map_mul,map_mul,map_pow,map_pow]
  unfold F
  ring

theorem weightedUnique (a g₂ g₃ : K) (A B U V : PowerSeries K) (ha : a ≠ 0)
    (hA : constantCoeff A = 1/a^2) (hU : constantCoeff U = 1/a^2)
    (hd : X*derivative A-2*A=C a*B)
    (he : B^2=4*A^3-C g₂*X^4*A-C g₃*X^6)
    (hd' : X*derivative U-2*U=C a*V)
    (he' : V^2=4*U^3-C g₂*X^4*U-C g₃*X^6) :
    A = U ∧ B = V := by
  have hn : C a ≠ (0 : PowerSeries K) := fun h => ha (by simpa using congrArg constantCoeff h)
  have hx : A = U := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    refine Q484.Height.normalizedX_unique _ _ _ _ ?_ ?_
      (weightedNormalize a g₂ g₃ A B hd he) (weightedNormalize a g₂ g₃ U V hd' he')
    · rw [map_mul,map_pow,constantCoeff_C,hA]
      field_simp
    · rw [map_mul,map_pow,constantCoeff_C,hU]
      field_simp
  refine ⟨hx,mul_left_cancel₀ hn ?_⟩
  rw [← hd,← hd',hx]

#print axioms weightedUnique
end Q484.HeightDisk
