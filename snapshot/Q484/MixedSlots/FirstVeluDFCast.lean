import Q484.Crystal.ExceptionNeroFirstVeluMatrixLift
import Q484.MixedSlots.FirstVeluTraceDF

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots

theorem firstVeluDFCast {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    {H : Type*} [Fintype H] (j : Fin 4) (a S : F) (ha : a ≠ 0) :
    let A := firstVeluMatrixLift j a S (Fintype.card H : F)
    (∀ v, (firstPeriodVeluDF A (firstQuotientScale j) v).1 = algebraMap F ℂ a * v.1) ∧
    (∀ v, (firstPeriodVeluDF A (firstQuotientScale j) v).2 =
      (algebraMap F ℂ S * v.1 + (Fintype.card H : ℂ) * v.2) / algebraMap F ℂ a) := by
  let A := firstVeluMatrixLift j a S (Fintype.card H : F)
  have h (r c : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M r c)
    (firstVeluMatrixLift_scale j a S (Fintype.card H : F))
  have h00 : (firstQuotientScale j : F) * A 0 0 = a := h 0 0
  have h10 : (firstQuotientScale j : F) * A 1 0 = S / a := h 1 0
  have h11 : (firstQuotientScale j : F) * A 1 1 = (Fintype.card H : F) / a := h 1 1
  have hn : algebraMap F ℂ a ≠ 0 := (map_ne_zero (algebraMap F ℂ)).mpr ha
  refine firstVeluTraceDF (H := H) A j _ _ hn (congrArg (algebraMap F ℂ) h00) ?_ ?_ ?_
  · simp [A, firstVeluMatrixLift]
  · rw [h10, map_div₀, mul_comm, div_mul_cancel₀ _ hn]
  · rw [h11, map_div₀, mul_comm, div_mul_cancel₀ _ hn, map_natCast]

#print axioms firstVeluDFCast
end Q484.Crystal.NeroFirstCopy
