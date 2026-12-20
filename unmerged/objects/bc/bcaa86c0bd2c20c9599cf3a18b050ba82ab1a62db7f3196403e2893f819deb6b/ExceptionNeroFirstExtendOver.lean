import Q484.Crystal.ExceptionNeroFirstExtend

namespace Q484.Crystal.NeroFirstCopy
theorem firstExtendOver {L F K H D : Type} [Field L] [Field F] [Field K]
    [NumberField L] [NumberField F] [Algebra L F] [Algebra F ℂ] [Algebra L ℂ]
    [IsScalarTower L F ℂ] [Algebra L K] [IsAlgClosed K] [Fintype H]
    (σ : F →+* K) (hσ : ∀ a, σ (algebraMap L F a) = algebraMap L K a)
    (V : H → D → L) (β : H → ℂ) (hb : ∀ i, IsAlgebraic ℚ (β i)) :
    ∃ E : IntermediateField F ℂ, NumberField E ∧
      ∃ (b : H → E) (u : D → E) (imag : E) (τ : E →+* K),
        (∀ r, algebraMap E ℂ (b r) = β r) ∧
        (∀ i, u i = ∑ r, algebraMap L E (V r i) * b r) ∧
        (∀ i, algebraMap E ℂ (u i) = exceptionNeroWeighted V β i) ∧
        (∀ a : L, algebraMap E ℂ (algebraMap L E a) = algebraMap L ℂ a) ∧
        imag ^ 2 = -1 ∧ algebraMap E ℂ imag = Complex.I ∧
        (∀ a, τ (algebraMap L E a) = algebraMap L K a) ∧
        (∀ z, τ (algebraMap F E z) = σ z) ∧
        ∀ i, τ (u i) = ∑ r, algebraMap L K (V r i) * τ (b r) := by
  letI : Algebra F K := σ.toAlgebra
  obtain ⟨E,hE,b,_,u,imag,τ,hb',_,hu,hw,_,hi,hc,hOver,he⟩ :=
    firstExtend K (fun r i => algebraMap L F (V r i)) β hb
      (fun _ : Empty => (0 : ℂ)) (fun i => nomatch i)
  have ht (a : L) : algebraMap E ℂ (algebraMap L E a) = algebraMap L ℂ a :=
    by rw [IsScalarTower.algebraMap_apply L F E, ← IsScalarTower.algebraMap_apply F E ℂ, ← IsScalarTower.algebraMap_apply L F ℂ]
  have eq (a : L) : algebraMap F E (algebraMap L F a) = algebraMap L E a :=
    (IsScalarTower.algebraMap_apply L F E a).symm
  refine ⟨E,hE,b,u,imag,τ,hb',?_,?_,ht,hi,hc,?_,hOver,?_⟩
  · intro i
    simpa only [eq] using hu i
  · intro i
    simpa only [exceptionNeroWeighted, ← IsScalarTower.algebraMap_apply L F ℂ] using hw i
  · intro a
    rw [← eq, hOver]
    exact hσ a
  · intro i
    have hh (a : L) : algebraMap F K (algebraMap L F a) = algebraMap L K a := hσ a
    simpa only [hh] using he i

#print axioms firstExtendOver
end Q484.Crystal.NeroFirstCopy



