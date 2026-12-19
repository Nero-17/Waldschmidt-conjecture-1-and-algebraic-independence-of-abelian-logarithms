import Q484.Crystal.ExceptionNeroFirstPeriodLong

namespace Q484.Crystal.NeroFirstCopy
open Matrix
variable {F : Type} [Field F]

/-- The long second row adds a₂/3 times the first row at the source and
b₂/3 times the first row at the target. -/
theorem firstVeluLongDF (a₂ b₂ a S N : F) :
    longPeriodShift (-b₂) * !![a,0;S/a,N/a] * longPeriodShift a₂ =
      !![a,0;S/a + b₂/3*a - N/a*(a₂/3),N/a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [longPeriodShift, Matrix.mul_apply, Fin.sum_univ_two, neg_div] <;> ring

theorem firstVeluShortDF (a₂ b₂ a c N : F) :
    longPeriodShift b₂ * !![a,0;c,N/a] * longPeriodShift (-a₂) =
      !![a,0;c - b₂/3*a + N/a*(a₂/3),N/a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [longPeriodShift, Matrix.mul_apply, Fin.sum_univ_two, neg_div] <;> ring

theorem firstVeluRecoverS (a₂ b₂ a S N c : F) (ha : a ≠ 0)
    (hc : c = S/a + b₂/3*a - N/a*(a₂/3)) :
    S = a*c - b₂/3*a^2 + N*(a₂/3) := by
  have cancel (x : F) : a * (x/a) = x := by
    rw [mul_comm, div_mul_cancel₀ _ ha]
  rw [hc, mul_sub, mul_add, ← mul_assoc a (N/a), cancel S, cancel N]
  ring

variable [NumberField F] [Algebra F ℂ]

set_option maxHeartbeats 1200000 in
theorem firstVeluLongPeriod (a₂ b₂ a S N : F)
    (Ω Ω' : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℚ)
    (period : (!![a,0;S/a,N/a]).map (algebraMap F ℂ) * Ω = Ω' * B.map (Rat.castHom ℂ)) :
    (!![a,0;S/a + b₂/3*a - N/a*(a₂/3),N/a]).map (algebraMap F ℂ) *
      ((longPeriodShift (-a₂)).map (algebraMap F ℂ) * Ω) =
      ((longPeriodShift (-b₂)).map (algebraMap F ℂ) * Ω') * B.map (Rat.castHom ℂ) := by
  have h := (firstPeriodLong (-a₂) (-b₂) !![a,0;S/a,N/a] Ω Ω' B period).1
  rw [neg_neg, firstVeluLongDF] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem firstVeluShortPeriod (a₂ b₂ a c N : F)
    (Ω Ω' : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℚ)
    (period : (!![a,0;c,N/a]).map (algebraMap F ℂ) * Ω = Ω' * B.map (Rat.castHom ℂ)) :
    (!![a,0;c - b₂/3*a + N/a*(a₂/3),N/a]).map (algebraMap F ℂ) *
      ((longPeriodShift a₂).map (algebraMap F ℂ) * Ω) =
      ((longPeriodShift b₂).map (algebraMap F ℂ) * Ω') * B.map (Rat.castHom ℂ) := by
  have h := (firstPeriodLong a₂ b₂ !![a,0;c,N/a] Ω Ω' B period).1
  rw [firstVeluShortDF] at h
  exact h

#print axioms firstVeluLongDF
#print axioms firstVeluShortDF
#print axioms firstVeluRecoverS
#print axioms firstVeluLongPeriod
#print axioms firstVeluShortPeriod
end Q484.Crystal.NeroFirstCopy
