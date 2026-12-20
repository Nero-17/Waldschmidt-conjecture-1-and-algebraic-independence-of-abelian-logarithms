import Q484.Crystal.ExceptionFourSpan
namespace Q484.Crystal
variable {K : Type} [Field K] [CharZero K]

def neroConcreteP (w : K) : Fin 4 → K × K :=
  ![(-4,3),(1,0),(-4,-3),(-13,3*w)]

def neroConcreteQ (w : K) : Fin 4 → K × K :=
  ![(-3,-4),(0,1),(3,-4),(3*w,-13)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem exceptionNeroConcreteDet (w : K) :
    (exceptionFourMatrix (neroConcreteP w) (neroConcreteQ w)).det =
      758160000*w^2*(169-9*w^2) := by
  have e : exceptionFourMatrix (neroConcreteP w) (neroConcreteQ w) =
      !![0,48*w,-208,-27*w,117;
         0,156,-325-36*w,156+75*w,-36*w;
         36*w,-156+75*w,-325+36*w,-156,0;
         -36*w,156+75*w,-325-36*w,156,0;
         0,-156,-325+36*w,-156+75*w,36*w] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exceptionFourMatrix, exceptionFourChoices, exceptionFourRow,
        neroConcreteP, neroConcreteQ] <;> ring
  rw [e, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Matrix.of_apply]
  norm_num [Fin.succAbove]
  ring

theorem exceptionNeroConcrete (w : K) (hw : w^2 = -3) :
    (exceptionFourMatrix (neroConcreteP w) (neroConcreteQ w)).det ≠ 0 := by
  rw [exceptionNeroConcreteDet, hw]
  norm_num

def neroConcreteNormalize (p : Fin 4 → K × K) (i : Fin 4) : K × K :=
  ((![5,1,5,14] : Fin 4 → K) i)⁻¹ • p i

set_option maxHeartbeats 1200000 in
theorem exceptionNeroConcreteNormalized (w : K) (hw : w^2 = -3) :
    (exceptionFourMatrix (neroConcreteNormalize (neroConcreteP w))
      (neroConcreteNormalize (neroConcreteQ w))).det ≠ 0 := by
  have e : exceptionFourMatrix (neroConcreteNormalize (neroConcreteP w))
      (neroConcreteNormalize (neroConcreteQ w)) =
      (350 : K)⁻¹ • exceptionFourMatrix (neroConcreteP w) (neroConcreteQ w) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exceptionFourMatrix, exceptionFourChoices, exceptionFourRow,
        neroConcreteNormalize, neroConcreteP, neroConcreteQ, Matrix.smul_apply] <;> ring
  rw [e, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by norm_num))) (exceptionNeroConcrete w hw)

#print axioms exceptionNeroConcreteNormalized
end Q484.Crystal
