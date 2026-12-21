import Q484.Crystal.ExceptionNeroFirstField

namespace Q484.Crystal.NeroFirstCopy

theorem firstExtendMap {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (K : Type) [Field K] [Algebra L K] [IsAlgClosed K]
    (E : IntermediateField L ℂ) [NumberField E] :
    ∃ τ : E →+* K, ∀ a, τ (algebraMap L E a) = algebraMap L K a := by
  letI : Algebra.IsAlgebraic L E :=
    ⟨fun x => ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral.tower_top :
      IsIntegral L x).isAlgebraic⟩
  let τ : E →ₐ[L] K := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.commutes⟩

theorem firstExtend {L H D Y : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (K : Type) [Field K] [Algebra L K] [IsAlgClosed K]
    [Fintype H] [Fintype Y] (V : H → D → L) (β : H → ℂ)
    (hb : ∀ i, IsAlgebraic ℚ (β i))
    (γ : Y → ℂ) (hg : ∀ i, IsAlgebraic ℚ (γ i)) :
    ∃ E : IntermediateField L ℂ, NumberField E ∧
      ∃ (b : H → E) (y : Y → E) (u : D → E) (imag : E) (τ : E →+* K),
        (∀ r, algebraMap E ℂ (b r) = β r) ∧
        (∀ r, algebraMap E ℂ (y r) = γ r) ∧
        (∀ i, u i = ∑ r, algebraMap L E (V r i) * b r) ∧
        (∀ i, algebraMap E ℂ (u i) = exceptionNeroWeighted V β i) ∧
        (∀ a : L, algebraMap E ℂ (algebraMap L E a) = algebraMap L ℂ a) ∧
        imag ^ 2 = -1 ∧ algebraMap E ℂ imag = Complex.I ∧
        (∀ a, τ (algebraMap L E a) = algebraMap L K a) ∧
        ∀ i, τ (u i) = ∑ r, algebraMap L K (V r i) * τ (b r) := by
  obtain ⟨E,hE,b,y,u,imag,hb',hy,hu,hw,ht,hi,hc,he⟩ := firstField V β hb γ hg
  letI : NumberField E := hE
  obtain ⟨τ,compat⟩ := firstExtendMap K E
  refine ⟨E,hE,b,y,u,imag,τ,hb',hy,hu,hw,ht,hi,hc,compat,?_⟩
  intro i
  simpa only [RingHom.comp_apply,compat] using he τ i

#print axioms firstExtend
end Q484.Crystal.NeroFirstCopy
