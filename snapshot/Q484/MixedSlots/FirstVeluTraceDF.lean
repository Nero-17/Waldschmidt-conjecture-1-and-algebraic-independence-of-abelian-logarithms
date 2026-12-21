import Q484.MixedSlots.FirstPeriodVeluDF

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots

theorem firstVeluTraceDF {F H : Type*} [Field F] [Algebra F ℂ] [Fintype H]
    (A : Matrix (Fin 2) (Fin 2) F) (j : Fin 4) (a S : ℂ) (ha : a ≠ 0)
    (scale : algebraMap F ℂ ((firstQuotientScale j : F) * A 0 0) = a)
    (zeroEntry : A 0 1 = 0)
    (lower : a * algebraMap F ℂ ((firstQuotientScale j : F) * A 1 0) = S)
    (diag : a * algebraMap F ℂ ((firstQuotientScale j : F) * A 1 1) = (Fintype.card H : ℂ)) :
    (∀ v, (firstPeriodVeluDF A (firstQuotientScale j) v).1 = a*v.1) ∧
    (∀ v, (firstPeriodVeluDF A (firstQuotientScale j) v).2 =
      (S*v.1 + (Fintype.card H : ℂ)*v.2)/a) := by
  constructor
  · intro v
    change algebraMap F ℂ ((firstQuotientScale j : F) * A 0 0) * v.1 +
      algebraMap F ℂ ((firstQuotientScale j : F) * A 0 1) * v.2 = _
    rw [scale, zeroEntry, mul_zero, map_zero, zero_mul, add_zero]
  · intro v
    change algebraMap F ℂ ((firstQuotientScale j : F) * A 1 0) * v.1 +
      algebraMap F ℂ ((firstQuotientScale j : F) * A 1 1) * v.2 = _
    apply (eq_div_iff ha).mpr
    rw [mul_comm _ a, mul_add, ← mul_assoc, lower, ← mul_assoc, diag]

#print axioms firstVeluTraceDF
end Q484.Crystal.NeroFirstCopy
