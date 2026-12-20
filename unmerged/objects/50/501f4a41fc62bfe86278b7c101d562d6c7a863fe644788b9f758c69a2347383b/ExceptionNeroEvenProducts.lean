import Q484.Crystal.ExceptionNeroWordsShift
import Q484.Crystal.ExceptionNeroMultiplierMerge
import Q484.Crystal.ExceptionNeroDropDirections
namespace Q484.Crystal
variable {K I : Type} [Field K] [Fintype I]

/-- Multipliers are external products, with an independent even degree
bound at each endpoint. -/
noncomputable def neroEvenProducts (K : Type) [Field K] (M : I → ℕ) :
    Submodule K ((I → NeroSL K) → K) :=
  Submodule.span K {f | ∃ (n : I → ℕ) (P : I → NeroSL K → K),
    (∀ i, n i ≤ M i ∧ Even (n i) ∧
      P i ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} (n i))) ∧
    f = (fun g => ∏ i, P i (g i))}

theorem exceptionNeroEvenProductsShift (M : I → ℕ)
    (A : I → NeroSL K) (F : (I → NeroSL K) → K) (hF : F ∈ neroEvenProducts K M) :
    neroRightTranslate A F ∈ neroEvenProducts K M := by
  let T : ((I → NeroSL K) → K) →ₗ[K] ((I → NeroSL K) → K) :=
    { toFun := neroRightTranslate A
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices h : neroEvenProducts K M ≤ (neroEvenProducts K M).comap T from h hF
  apply Submodule.span_le.mpr
  rintro _ ⟨n,P,hP,rfl⟩
  apply Submodule.subset_span
  exact ⟨n,fun i g => P i ⟨g.val * (A i).val, by
    rw [Matrix.det_mul,g.property,(A i).property,one_mul]⟩,
    fun i => ⟨(hP i).1,(hP i).2.1,exceptionNeroWordsShift (A i) (n i) (P i) (hP i).2.2⟩,rfl⟩

#print axioms exceptionNeroEvenProductsShift
end Q484.Crystal
