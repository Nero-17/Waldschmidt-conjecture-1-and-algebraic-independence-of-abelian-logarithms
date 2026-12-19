import Q484.Crystal.ExceptionNeroShears
import Q484.Crystal.ExceptionNeroMultiplierMerge

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {L I H : Type} [Field L] [Algebra L ℂ]

def neroGateCast (g : NeroSL L) : NeroSL ℂ :=
  ⟨g.val.map (algebraMap L ℂ), ((algebraMap L ℂ).map_det g.val).symm.trans
    ((congrArg (algebraMap L ℂ) g.property).trans (map_one _))⟩

private theorem gateNatCast (b : I × Fin 5 → ℕ) :
    ∃ A : I → NeroSL L, (fun i => neroGateCast (A i)) = neroNatShears b := by
  refine ⟨fun i => ⟨fiveShears (fun j => (b (i,j) : L)), fiveShears_det _⟩, ?_⟩
  funext i
  apply Subtype.ext
  change (fiveShears (fun j => (b (i,j) : L))).map (algebraMap L ℂ) =
    fiveShears (fun j => (b (i,j) : ℂ))
  have up (n : ℕ) : (upperShear (n : L)).map (algebraMap L ℂ) = upperShear (n : ℂ) := by
    ext a c
    fin_cases a <;> fin_cases c <;> simp [upperShear]
  have lo (n : ℕ) : (lowerShear (n : L)).map (algebraMap L ℂ) = lowerShear (n : ℂ) := by
    ext a c
    fin_cases a <;> fin_cases c <;> simp [lowerShear]
  simp only [fiveShears, Matrix.map_mul, up, lo]

variable [Fintype H]

private theorem gateDenseRange (V : (I → NeroSL ℂ) → H → ℂ)
    (P : H → MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hp : ∀ A h, eval (neroCoordinates A) (P h) = V A h)
    (S : Submodule ℂ (H → ℂ)) (hs : ∀ b, V (neroNatShears b) ∈ S)
    (A : I → NeroSL ℂ) : V A ∈ S := by
  classical
  have vanish (f : (H → ℂ) →ₗ[ℂ] ℂ) (hf : ∀ v ∈ S, f v = 0) : f (V A) = 0 := by
    let Q := ∑ h : H, P h * C (f (Pi.single h 1))
    have eq (B : I → NeroSL ℂ) : eval (neroCoordinates B) Q = f (V B) := by
      have dec : (∑ h : H, V B h • (Pi.single h 1 : H → ℂ)) = V B := by
        funext h
        simp [Finset.sum_apply, Pi.single_apply]
      unfold Q
      simp only [map_sum, map_mul, eval_C, hp]
      exact (show f (∑ h : H, V B h • (Pi.single h 1 : H → ℂ)) =
        ∑ h : H, V B h * f (Pi.single h 1) by simp [map_sum, map_smul]).symm.trans
          (congrArg f dec)
    rw [← eq]
    exact neroNatShearsDense Q (fun b => (eq _).trans (hf _ (hs b))) A
  let B := Module.Free.chooseBasis ℂ ((H → ℂ) ⧸ S)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply B.repr.injective
  apply Finsupp.ext
  intro j
  rw [map_zero, Finsupp.zero_apply]
  apply vanish ((B.coord j).comp S.mkQ)
  intro v hv
  have hz : S.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hv
  rw [LinearMap.comp_apply, hz, map_zero]

theorem exceptionNeroGateShiftGround (G : H → I → NeroSL L)
    (F : (I → NeroSL ℂ) → ℂ) (F₀ : (I → NeroSL L) → L)
    (hc : ∀ x, F (fun i => neroGateCast (x i)) = algebraMap L ℂ (F₀ x))
    (P : H → MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hp : ∀ A h, eval (neroCoordinates A) (P h) =
      neroRightTranslate A F (fun i => neroGateCast (G h i)))
    (A : I → NeroSL ℂ) :
    (fun h => neroRightTranslate A F (fun i => neroGateCast (G h i))) ∈
      Submodule.span ℂ (Set.range (fun B : I → NeroSL L =>
        fun h => algebraMap L ℂ (neroRightTranslate B F₀ (G h)))) := by
  refine gateDenseRange (fun B h => neroRightTranslate B F (fun i => neroGateCast (G h i)))
    P hp _ ?_ A
  intro b
  obtain ⟨B,hB⟩ := gateNatCast (L := L) b
  rw [← hB]
  apply Submodule.subset_span
  refine ⟨B,?_⟩
  funext h
  simp only [neroRightTranslate]
  rw [← hc]
  apply congrArg F
  funext i
  apply Subtype.ext
  simp only [neroGateCast, Matrix.map_mul]

#print axioms exceptionNeroGateShiftGround
end
end Q484.Crystal
