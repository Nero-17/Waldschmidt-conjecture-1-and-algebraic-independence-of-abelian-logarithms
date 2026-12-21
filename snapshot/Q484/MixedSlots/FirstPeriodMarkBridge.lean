import Q484.MixedSlots.FirstPeriodMarkUnique
namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull IsLocalRing

theorem firstPeriodMarkBridge {I K : Type} [Field K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (E : I ⊕ (I × Fin 4) → WeierstrassCurve K)
    (D : I ⊕ (I × Fin 4) → WeierstrassCurve (ResidueField B))
    {A : I ⊕ (I × Fin 4) → Type} [∀ i, AddCommGroup (A i)] {C : Type} [AddCommGroup C]
    (a : ∀ i, A i ≃+ (E i).toAffine.Point) (b : ∀ i, (D i).toAffine.Point ≃+ C)
    (u : ∀ l : I × Fin 4, A (.inl l.1) →+ A (.inr l))
    (φ : ∀ l : I × Fin 4, (E (.inl l.1)).toAffine.Point →+ (E (.inr l)).toAffine.Point)
    (q : ∀ l : I × Fin 4, (D (.inl l.1)).toAffine.Point →+ (D (.inr l)).toAffine.Point)
    (β : Fin 4 → C →+ C)
    (r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point)
    (hr : ∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i))
    (chart : ∀ l z, a (.inr l) (u l z) = φ l (a (.inl l.1) z))
    (comm : ∀ l z, q l (r (.inl l.1) z) = r (.inr l) (φ l z))
    (tag : ∀ l z, b (.inr l) (q l z) = β l.2 (b (.inl l.1) z)) :
    ∀ s : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point,
      (∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (s i)) →
      ∀ l z, b (.inr l) (s (.inr l) (a (.inr l) (u l z))) =
        β l.2 (b (.inl l.1) (s (.inl l.1) (a (.inl l.1) z))) := by
  exact firstPeriodMarkUnique (T := I × Fin 4) B E D (fun l => .inl l.1) Sum.inr
    a b u q (fun l => β l.2) r hr (fun l z => by rw [chart,comm]) tag

#print axioms firstPeriodMarkBridge
end Q484.MixedSlots
