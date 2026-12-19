import Q484.Crystal.ExceptionNeroGatePoly
import Q484.Crystal.ExceptionNeroEvenGround
import Q484.Crystal.ExceptionNeroGateSpan

namespace Q484.Crystal
variable {I L H : Type} [Field L] [Algebra L ℂ] [Fintype I] [Fintype H]
set_option maxHeartbeats 800000

theorem exceptionNeroGateGround (M : I → ℕ) (G : H → I → NeroSL L)
    (F : (I → NeroSL ℂ) → ℂ) (F₀ : (I → NeroSL L) → L)
    (hc : ∀ x, F (fun i => neroGateCast (x i)) = algebraMap L ℂ (F₀ x))
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hf : ∀ x, F x = MvPolynomial.eval (neroCoordinates x) Q) :
    ∀ f ∈ neroGateSpan M F, (fun h => f (fun i => neroGateCast (G h i))) ∈
      Submodule.span ℂ (Set.range fun z : ↥(neroGateSpan M F₀) =>
        fun h => algebraMap L ℂ (z.val (G h))) := by
  classical
  let S := Submodule.span ℂ (Set.range fun z : ↥(neroGateSpan M F₀) =>
    fun h => algebraMap L ℂ (z.val (G h)))
  let restrictGrid : ((I → NeroSL ℂ) → ℂ) →ₗ[ℂ] (H → ℂ) :=
    LinearMap.pi fun h => LinearMap.proj (fun i => neroGateCast (G h i))
  suffices h : neroGateSpan M F ≤ S.comap restrictGrid from fun _ hx => h hx
  apply Submodule.span_le.mpr
  rintro _ ⟨A,P,hP,rfl⟩
  let mult : (H → ℂ) →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun z h => z h * neroRightTranslate A P (fun i => neroGateCast (G h i))
      map_add' := by intros; funext h; exact add_mul _ _ _
      map_smul' := by intros; funext h; exact mul_assoc _ _ _ }
  suffices left : Submodule.span ℂ (Set.range (fun B : I → NeroSL L =>
      fun h => algebraMap L ℂ (neroRightTranslate B F₀ (G h)))) ≤ S.comap mult from
    left (exceptionNeroGatePolyGround G F F₀ hc Q hf A)
  apply Submodule.span_le.mpr
  rintro _ ⟨B,rfl⟩
  let multB : ((I → NeroSL L) → ℂ) →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun z h => algebraMap L ℂ (neroRightTranslate B F₀ (G h)) * z (G h)
      map_add' := by intros; funext h; exact mul_add _ _ _
      map_smul' := by intros; funext h; exact mul_left_comm _ _ _ }
  suffices right : Submodule.span ℂ ((fun f : (I → NeroSL L) → L =>
      fun g => algebraMap L ℂ (f g)) '' (neroEvenProducts L M : Set ((I → NeroSL L) → L))) ≤
      S.comap multB from
    right (exceptionNeroEvenGround (L:=L) M _ (exceptionNeroEvenProductsShift M A P hP))
  apply Submodule.span_le.mpr
  rintro _ ⟨Y,hY,rfl⟩
  have prod : neroRightTranslate B F₀ * Y ∈ neroGateSpan M F₀ :=
    exceptionNeroMultiplierStable (neroGateSpan M F₀) (neroEvenProducts L M)
      (exceptionNeroGateStable M F₀) (exceptionNeroEvenProductsShift M)
      B F₀ (exceptionNeroGateStart M F₀) Y hY
  change multB (fun g => algebraMap L ℂ (Y g)) ∈ S
  apply Submodule.subset_span
  refine ⟨⟨_,prod⟩,?_⟩
  funext h
  exact map_mul (algebraMap L ℂ) (neroRightTranslate B F₀ (G h)) (Y (G h))

#print axioms exceptionNeroGateGround
end Q484.Crystal
