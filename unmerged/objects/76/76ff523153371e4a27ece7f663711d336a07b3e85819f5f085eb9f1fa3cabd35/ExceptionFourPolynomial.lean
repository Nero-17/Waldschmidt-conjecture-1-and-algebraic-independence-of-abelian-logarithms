import Q484.Crystal.ExceptionFourWitness
import Q484.CrystalFull.ManyCharts
namespace Q484.Crystal
open Q484.JointCrystal Q484.CrystalFull Matrix MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def exceptionFourPolynomial (K : Type) [Field K] :
    MvPolynomial (Slots (Fin 4)) K :=
  (exceptionFourMatrix (fun i => (X (i,0,0), X (i,0,1)))
    (fun i => (X (i,1,0), X (i,1,1)))).det

theorem exceptionFourEval (T : Fin 4 → Frame K) :
    aeval (entries T) (exceptionFourPolynomial K) =
    (exceptionFourMatrix (fun i => (T i 0 0,T i 0 1))
      (fun i => (T i 1 0,T i 1 1))).det := by
  unfold exceptionFourPolynomial
  rw [AlgHom.map_det]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exceptionFourMatrix, exceptionFourChoices, exceptionFourRow, entries]

theorem exceptionFourNonempty (K : Type) [Field K] :
    ∃ T : Fin 4 → Frame K, (∀ i, (T i).det = 1) ∧
        aeval (entries T) (exceptionFourPolynomial K) ≠ 0 := by
  let p := exceptionFourUpper K
  let q := exceptionFourLower K
  let T : Fin 4 → Frame K := fun i => !![(p i).1,(p i).2;(q i).1,(q i).2]
  refine ⟨T,fun i => ?_,?_⟩
  · rw [Matrix.det_fin_two]
    exact (exceptionFourWitness K).1 i
  · rw [exceptionFourEval]
    exact (exceptionFourWitness K).2

#print axioms exceptionFourNonempty
end
end Q484.Crystal
