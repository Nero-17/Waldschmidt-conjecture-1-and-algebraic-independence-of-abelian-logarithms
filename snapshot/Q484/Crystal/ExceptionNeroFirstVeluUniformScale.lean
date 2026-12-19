import Q484.Crystal.ExceptionNeroFirstVeluMatrixLift

namespace Q484.Crystal.NeroFirstCopy

variable {I F : Type} [Field F] [CharZero F]

theorem firstVeluUniformRow (a S N : I × Fin 4 → F) :
    let A := fun l : I × Fin 4 => firstVeluMatrixLift l.2 (a l) (S l) (N l)
    (∀ l : I × Fin 4, (firstQuotientScale l.2 : F) * A l 0 0 = a l) ∧
      ∀ l, A l 0 1 = 0 := by
  refine ⟨?_, fun l => firstVeluMatrixLift_zero l.2 (a l) (S l) (N l)⟩
  intro l
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0)
    (firstVeluMatrixLift_scale l.2 (a l) (S l) (N l))

theorem firstVeluUniformScale [Algebra F ℂ] (a S N : I × Fin 4 → F)
    {T : I × Fin 4 → Type*} (src dst : ∀ l, ℂ → T l)
    (native : ∀ l z, src l z = dst l (algebraMap F ℂ (a l) * z)) :
    let A := fun l : I × Fin 4 => firstVeluMatrixLift l.2 (a l) (S l) (N l)
    (∀ (l : I × Fin 4) z, src l z =
      dst l (algebraMap F ℂ ((firstQuotientScale l.2 : F) * A l 0 0) * z)) ∧
      ∀ l, A l 0 1 = 0 := by
  obtain ⟨row, zeroEntry⟩ := firstVeluUniformRow a S N
  refine ⟨?_, zeroEntry⟩
  intro l z
  rw [row l]
  exact native l z

#print axioms firstVeluUniformRow
#print axioms firstVeluUniformScale
end Q484.Crystal.NeroFirstCopy
