import Q484.Crystal.ExceptionNeroGateShiftGround

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I H L : Type} [Field L] [Algebra L ℂ]

def neroGatePoly (g : I → NeroSL ℂ) (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ) :
    MvPolynomial (I × Fin 2 × Fin 2) ℂ :=
  bind₁ (fun k : I × Fin 2 × Fin 2 =>
    ∑ j : Fin 2, C ((g k.1).val k.2.1 j) * X (k.1,j,k.2.2)) Q

theorem exceptionNeroGatePoly (g A : I → NeroSL ℂ)
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (F : (I → NeroSL ℂ) → ℂ) (hf : ∀ x, F x = eval (neroCoordinates x) Q) :
    eval (neroCoordinates A) (neroGatePoly g Q) = neroRightTranslate A F g := by
  let u := fun k : I × Fin 2 × Fin 2 =>
    ∑ j : Fin 2, C ((g k.1).val k.2.1 j) * X (k.1,j,k.2.2)
  have comp : (aeval (neroCoordinates A) : MvPolynomial (I × Fin 2 × Fin 2) ℂ →ₐ[ℂ] ℂ).comp
      (aeval u) = aeval (fun k : I × Fin 2 × Fin 2 =>
        ((g k.1).val * (A k.1).val) k.2.1 k.2.2) := by
    ext k
    simp [u, neroCoordinates, Matrix.mul_apply]
  unfold neroRightTranslate
  rw [hf]
  exact DFunLike.congr_fun comp Q

theorem exceptionNeroGatePolyGround [Fintype H] (G : H → I → NeroSL L)
    (F : (I → NeroSL ℂ) → ℂ) (F₀ : (I → NeroSL L) → L)
    (hc : ∀ x, F (fun i => neroGateCast (x i)) = algebraMap L ℂ (F₀ x))
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hf : ∀ x, F x = eval (neroCoordinates x) Q) (A : I → NeroSL ℂ) :
    (fun h => neroRightTranslate A F (fun i => neroGateCast (G h i))) ∈
      Submodule.span ℂ (Set.range (fun B : I → NeroSL L =>
        fun h => algebraMap L ℂ (neroRightTranslate B F₀ (G h)))) :=
  exceptionNeroGateShiftGround G F F₀ hc
    (fun h => neroGatePoly (fun i => neroGateCast (G h i)) Q)
    (fun B _ => exceptionNeroGatePoly _ B Q F hf) A

#print axioms exceptionNeroGatePolyGround
end
end Q484.Crystal
