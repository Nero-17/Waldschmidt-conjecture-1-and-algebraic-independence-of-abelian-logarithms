import Q484.Crystal.ExceptionNormCastN6

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I L K : Type} [Field L] [Field K] [Algebra L K]

theorem neroNormMateCastN6_aeval (bar : L ≃+* L) (f : MvPolynomial (I × Fin 3) L)
    (x : I → NeroSL K) :
    aeval (neroNormCoordinatesN6 x) (neroNormMateN6 bar (neroNormCastN6 f)) =
      eval₂Hom ((algebraMap L K).comp bar.toRingHom)
        (neroEvenCoordsN6 (fun i => neroMateSL (RingEquiv.refl K) (x i))) f := by
  let F : MvPolynomial (I × Fin 3) L →ₐ[L] MvPolynomial (I × Fin 2 × Fin 2) L :=
    aeval (fun t : I × Fin 3 =>
      ![X (t.1,0,0) * X (t.1,0,0), X (t.1,0,0) * X (t.1,0,1),
        X (t.1,0,0) * X (t.1,1,0)] t.2)
  let G : MvPolynomial (I × Fin 2 × Fin 2) L →+* MvPolynomial (I × Fin 2 × Fin 2) L :=
    eval₂Hom (C.comp bar.toRingHom) (fun k =>
      if k.2.1 = 0 then X (k.1,1,k.2.2) else -X (k.1,0,k.2.2))
  suffices h : (aeval (neroNormCoordinatesN6 x)).toRingHom.comp (G.comp F.toRingHom) =
      eval₂Hom ((algebraMap L K).comp bar.toRingHom)
        (neroEvenCoordsN6 (fun i => neroMateSL (RingEquiv.refl K) (x i))) from
    DFunLike.congr_fun h f
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [F, G, MvPolynomial.algebraMap_eq]
  · rintro ⟨i,j⟩
    fin_cases j <;> simp [F, G, neroEvenCoordsN6, neroNormCoordinatesN6, neroMateSL,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end
end Q484.Crystal
