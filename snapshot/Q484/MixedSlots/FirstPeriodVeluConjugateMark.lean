import Q484.MixedSlots.FirstPeriodVeluConjugate
import Q484.Crystal.TraceResidueMap

namespace Q484.MixedSlots
open Q484.Crystal
set_option maxHeartbeats 2000000

theorem firstPeriodVeluConjugateMark {R K k I : Type} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (i : R →+* K) (π : R →+* k)
    {P : I ⊕ (I × Fin 4) → Type} [∀ j, AddCommGroup (P j)]
    {E : I ⊕ (I × Fin 4) → WeierstrassCurve K} [∀ j, (E j).IsElliptic]
    {D : I ⊕ (I × Fin 4) → WeierstrassCurve k} [∀ j, (D j).IsElliptic]
    {U : Type} [AddCommGroup U]
    (ga : ∀ j, P j ≃+ (E j).toAffine.Point)
    (u : ∀ l : I × Fin 4, P (.inl l.1) →+ P (.inr l))
    (src : ∀ j : I, (D (.inl j)).toAffine.Point ≃+ U)
    (β : Fin 4 → U →+ U)
    (target : ∀ l : I × Fin 4,
      let φ := (ga (.inr l)).toAddMonoidHom.comp
        ((u l).comp (ga (.inl l.1)).symm.toAddMonoidHom)
      ∃ b : (D (.inr l)).toAffine.Point ≃+ U,
        ∀ (r : (E (.inl l.1)).toAffine.Point →+ (D (.inl l.1)).toAffine.Point)
          (s : (E (.inr l)).toAffine.Point →+ (D (.inr l)).toAffine.Point),
          TracePointResidue i π (E (.inl l.1)) (D (.inl l.1)) r →
          TracePointResidue i π (E (.inr l)) (D (.inr l)) s →
          ∀ x, b (s (φ x)) = β l.2 (src l.1 (r x))) :
    ∃ targetMark : ∀ l, (D (.inr l)).toAffine.Point ≃+ U,
      ∀ r : ∀ j, (E j).toAffine.Point →+ (D j).toAffine.Point,
        (∀ j, TracePointResidue i π (E j) (D j) (r j)) →
        ∀ l z, targetMark l (r (.inr l) (ga (.inr l) (u l z))) =
          β l.2 (src l.1 (r (.inl l.1) (ga (.inl l.1) z))) := by
  refine ⟨fun l => (target l).choose, ?_⟩
  intro r hr l z
  have h := (target l).choose_spec (r (.inl l.1)) (r (.inr l))
    (hr (.inl l.1)) (hr (.inr l)) (ga (.inl l.1) z)
  change (target l).choose (r (.inr l) (ga (.inr l) (u l
    ((ga (.inl l.1)).symm (ga (.inl l.1) z))))) = _ at h
  rw [AddEquiv.symm_apply_apply] at h
  exact h

#print axioms firstPeriodVeluConjugateMark
end Q484.MixedSlots
