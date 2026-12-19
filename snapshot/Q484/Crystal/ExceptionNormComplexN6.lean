import Q484.Crystal.ExceptionNormMateN6
import Q484.Crystal.ExceptionNeroGateShiftGround
import Q484.Crystal.ExceptionNeroDense

namespace Q484.Crystal
open MvPolynomial
variable {I L : Type} [Field L] [Algebra L ℂ]

theorem neroNormComplexN6_cast (P : MvPolynomial (I × Fin 2 × Fin 2) L)
    (x : I → NeroSL L) :
    eval (neroCoordinates (fun i => neroGateCast (x i)))
      (MvPolynomial.map (algebraMap L ℂ) P) =
      algebraMap L ℂ (eval (neroNormCoordinatesN6 x) P) := by
  suffices h : (eval (neroCoordinates (fun i => neroGateCast (x i)))).comp
      (MvPolynomial.map (algebraMap L ℂ)) =
      (algebraMap L ℂ).comp (eval (neroNormCoordinatesN6 x)) from DFunLike.congr_fun h P
  apply MvPolynomial.ringHom_ext
  · intro a
    simp
  · intro t
    simp [neroCoordinates, neroGateCast, neroNormCoordinatesN6]

theorem neroNormComplexN6_aeval (P : MvPolynomial (I × Fin 2 × Fin 2) L)
    (y : I → NeroSL ℂ) :
    eval (neroCoordinates y) (MvPolynomial.map (algebraMap L ℂ) P) =
      aeval (neroNormCoordinatesN6 y) P := by
  rw [← eval₂_eq_eval_map]
  rfl

#print axioms neroNormComplexN6_cast
#print axioms neroNormComplexN6_aeval
end Q484.Crystal
