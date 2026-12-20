import Q484.Crystal.ExceptionNormMateN6
import Q484.Crystal.ExceptionNeroSquareAct

namespace Q484.Crystal
open MvPolynomial

private theorem normShearsEvalN6 {I L K : Type} [Field L] [Field K] [Algebra L K]
    (z : I × Fin 5 → K) (R : MvPolynomial (I × Fin 2 × Fin 2) L) :
    aeval z (aeval (fun t : I × Fin 2 × Fin 2 =>
      neroSquareShears (fun j => (X (t.1,j) : MvPolynomial (I × Fin 5) L)) t.2.1 t.2.2) R) =
      aeval (fun t => fiveShears (fun j => z (t.1,j)) t.2.1 t.2.2) R := by
  let U (t : I × Fin 2 × Fin 2) : MvPolynomial (I × Fin 5) L :=
    neroSquareShears (fun j => X (t.1,j)) t.2.1 t.2.2
  have h : (aeval z : MvPolynomial (I × Fin 5) L →ₐ[L] K).comp (aeval U) =
      aeval (fun t => fiveShears (fun j => z (t.1,j)) t.2.1 t.2.2) := by
    ext t
    simp only [AlgHom.comp_apply, aeval_X]
    have hu := exceptionNeroSquareShears (fun j => X (t.1,j))
      (aeval z : MvPolynomial (I × Fin 5) L →ₐ[L] K).toRingHom
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X] at hu
    exact congrArg (fun A => A t.2.1 t.2.2) hu
  exact DFunLike.congr_fun h R

theorem exceptionNormTransferN6 {I L K : Type} [Field L] [Infinite L] [Field K] [Algebra L K]
    (P Q : MvPolynomial (I × Fin 2 × Fin 2) L)
    (h : ∀ x : I → NeroSL L, eval (neroNormCoordinatesN6 x) P = eval (neroNormCoordinatesN6 x) Q)
    (x : I → NeroSL K) :
    aeval (neroNormCoordinatesN6 x) P = aeval (neroNormCoordinatesN6 x) Q := by
  classical
  let U (t : I × Fin 2 × Fin 2) : MvPolynomial (I × Fin 5) L :=
    neroSquareShears (fun j => X (t.1,j)) t.2.1 t.2.2
  have he : aeval U P = aeval U Q := by
    apply MvPolynomial.funext
    intro z
    exact (normShearsEvalN6 z P).trans
      ((h (fun i => ⟨fiveShears (fun j => z (i,j)), fiveShears_det _⟩)).trans
        (normShearsEvalN6 z Q).symm)
  choose z hz using fun i => fiveShears_surj (x i).val (x i).property
  have hm : (fun t : I × Fin 2 × Fin 2 => fiveShears (z t.1) t.2.1 t.2.2) =
      neroNormCoordinatesN6 x := by
    funext t
    rw [hz]
    rfl
  rw [← hm]
  let w (t : I × Fin 5) := z t.1 t.2
  exact (normShearsEvalN6 w P).symm.trans
    ((congrArg (aeval w : MvPolynomial (I × Fin 5) L →ₐ[L] K) he).trans (normShearsEvalN6 w Q))

#print axioms exceptionNormTransferN6
end Q484.Crystal
