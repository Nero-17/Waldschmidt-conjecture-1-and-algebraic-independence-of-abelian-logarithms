import Q484.Crystal.ExceptionNormReadTestN6
namespace Q484.Crystal.NeroFirstCopy

theorem firstModeUnit {L : Type} [Field L] [CharZero L] (w₀ : L) (hsq : w₀^2 = -3)
    (i : Fin 4) :
    (neroModeMatrix (neroConcreteNormalize (neroConcreteP w₀))
       (neroConcreteNormalize (neroConcreteQ w₀)) i).det = 1 := by
  fin_cases i <;> norm_num [neroModeMatrix, Matrix.det_fin_two, neroConcreteNormalize,
    neroConcreteP, neroConcreteQ] <;> ring_nf
  all_goals rw [hsq]; norm_num

#print axioms firstModeUnit
end Q484.Crystal.NeroFirstCopy
