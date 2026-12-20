import Q484.Crystal.ExceptionFourSpan
namespace Q484.Crystal
open Matrix
noncomputable section
variable {K : Type} [Field K]

def exceptionFourUpper (K : Type) [Field K] : Fin 4 → K × K :=
  ![(1,0),(1,0),(0,1),(0,1)]
def exceptionFourLower (K : Type) [Field K] : Fin 4 → K × K :=
  ![(1,1),(0,1),(-1,-1),(-1,0)]

theorem exceptionFourWitness (K : Type) [Field K] :
    let p := exceptionFourUpper K
    let q := exceptionFourLower K
    (∀ i, (p i).1*(q i).2-(p i).2*(q i).1=1) ∧
    (exceptionFourMatrix p q).det ≠ 0 := by
  intro p q
  constructor
  · intro i
    fin_cases i <;> simp [p,q,exceptionFourUpper,exceptionFourLower]
  let B : Matrix (Fin 5) (Fin 5) K :=
    !![-1,0,1,1,0; 1,0,-1,0,0; -1,0,0,0,0; 1,-1,0,0,0; -1,1,0,0,1]
  have he : exceptionFourMatrix p q =
      !![0,0,-1,0,0; 0,0,-1,-1,0; 0,-1,-1,0,0; 1,1,0,0,0; 0,0,0,1,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exceptionFourMatrix, exceptionFourChoices, exceptionFourRow,
        p,q,exceptionFourUpper,exceptionFourLower]
  have hi : B * exceptionFourMatrix p q = 1 := by
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  intro hz
  have hh := congrArg Matrix.det hi
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hh
  exact zero_ne_one hh

#print axioms exceptionFourWitness
end
end Q484.Crystal
