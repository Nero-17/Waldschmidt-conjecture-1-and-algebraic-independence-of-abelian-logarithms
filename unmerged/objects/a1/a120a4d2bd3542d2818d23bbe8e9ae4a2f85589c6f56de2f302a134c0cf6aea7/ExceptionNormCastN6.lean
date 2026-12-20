import Q484.Crystal.ExceptionNormEvenN6
import Q484.Crystal.ExceptionNormMateN6

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I L K : Type} [Field L] [Field K]

def neroNormCastN6 (f : MvPolynomial (I × Fin 3) L) :
    MvPolynomial (I × Fin 2 × Fin 2) L :=
  aeval (fun t : I × Fin 3 =>
    ![X (t.1,0,0) * X (t.1,0,0), X (t.1,0,0) * X (t.1,0,1),
      X (t.1,0,0) * X (t.1,1,0)] t.2) f

theorem neroNormCastN6_aeval [Algebra L K] (f : MvPolynomial (I × Fin 3) L)
    (x : I → NeroSL K) :
    aeval (neroNormCoordinatesN6 x) (neroNormCastN6 f) = aeval (neroEvenCoordsN6 x) f := by
  let F : MvPolynomial (I × Fin 3) L →ₐ[L] MvPolynomial (I × Fin 2 × Fin 2) L :=
    aeval (fun t : I × Fin 3 =>
      ![X (t.1,0,0) * X (t.1,0,0), X (t.1,0,0) * X (t.1,0,1),
        X (t.1,0,0) * X (t.1,1,0)] t.2)
  suffices h : (aeval (neroNormCoordinatesN6 x)).comp F = aeval (neroEvenCoordsN6 x) from
    DFunLike.congr_fun h f
  ext ⟨i,j⟩
  fin_cases j <;> simp [F, neroEvenCoordsN6, neroNormCoordinatesN6]

theorem neroNormCastN6_eval (f : MvPolynomial (I × Fin 3) L) (x : I → NeroSL L) :
    eval (neroNormCoordinatesN6 x) (neroNormCastN6 f) = eval (neroEvenCoordsN6 x) f := by
  simpa only [aeval_eq_eval] using neroNormCastN6_aeval f x

#print axioms neroNormCastN6_aeval
#print axioms neroNormCastN6_eval
end
end Q484.Crystal
