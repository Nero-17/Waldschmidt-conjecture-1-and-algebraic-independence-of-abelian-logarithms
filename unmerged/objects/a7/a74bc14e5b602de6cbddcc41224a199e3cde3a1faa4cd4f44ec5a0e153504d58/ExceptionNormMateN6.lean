import Q484.Crystal.ExceptionNeroGateMate

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {I L : Type} [Field L]

def neroNormCoordinatesN6 (x : I → NeroSL L) (k : I × Fin 2 × Fin 2) : L :=
  (x k.1).val k.2.1 k.2.2

def neroNormMateN6 (bar : L ≃+* L) (P : MvPolynomial (I × Fin 2 × Fin 2) L) :
    MvPolynomial (I × Fin 2 × Fin 2) L :=
  eval₂Hom (C.comp bar.toRingHom) (fun k =>
    if k.2.1 = 0 then X (k.1,1,k.2.2) else -X (k.1,0,k.2.2)) P

theorem neroNormMateN6_eval (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (P : MvPolynomial (I × Fin 2 × Fin 2) L) (x : I → NeroSL L) :
    eval (neroNormCoordinatesN6 x) (neroNormMateN6 bar P) =
      bar (eval (neroNormCoordinatesN6 (fun i => neroMateSL bar (x i))) P) := by
  let F : MvPolynomial (I × Fin 2 × Fin 2) L →+* MvPolynomial (I × Fin 2 × Fin 2) L :=
    eval₂Hom (C.comp bar.toRingHom) (fun k =>
      if k.2.1 = 0 then X (k.1,1,k.2.2) else -X (k.1,0,k.2.2))
  suffices h : (eval (neroNormCoordinatesN6 x)).comp F =
      bar.toRingHom.comp (eval (neroNormCoordinatesN6 (fun i => neroMateSL bar (x i)))) from
    DFunLike.congr_fun h P
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [F]
  · rintro ⟨i,j,k⟩
    fin_cases j <;> simp [F, neroNormCoordinatesN6, neroMateSL, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb]

end
end Q484.Crystal

