import Q484.MixedSlots.FirstPeriodMarkBridge
import Q484.MixedSlots.FirstPeriodTagFamily
namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull IsLocalRing

theorem firstPeriodTagMarkBridge {I K : Type} [Field K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (E : I ⊕ (I × Fin 4) → WeierstrassCurve K)
    (D : I ⊕ (I × Fin 4) → WeierstrassCurve (ResidueField B))
    {A : I ⊕ (I × Fin 4) → Type} [∀ i, AddCommGroup (A i)] {C : Type} [AddCommGroup C]
    (a : ∀ i, A i ≃+ (E i).toAffine.Point) (src : ∀ i, (D (.inl i)).toAffine.Point ≃+ C)
    (u : ∀ l : I × Fin 4, A (.inl l.1) →+ A (.inr l))
    (φ : ∀ l : I × Fin 4, (E (.inl l.1)).toAffine.Point →+ (E (.inr l)).toAffine.Point)
    (q : ∀ l : I × Fin 4, (D (.inl l.1)).toAffine.Point →+ (D (.inr l)).toAffine.Point)
    (β : Fin 4 → C →+ C)
    (r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point)
    (hr : ∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i))
    (chart : ∀ l z, a (.inr l) (u l z) = φ l (a (.inl l.1) z))
    (comm : ∀ l z, q l (r (.inl l.1) z) = r (.inr l) (φ l z))
    (h : ∀ l : I × Fin 4, ∃ b : (D (.inr l)).toAffine.Point ≃+ C,
      ∀ z, b (q l z) = β l.2 (src l.1 z)) :
    ∃ b : ∀ i, (D i).toAffine.Point ≃+ C, (∀ i, b (.inl i) = src i) ∧
      ∀ s : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point,
        (∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (s i)) →
        ∀ (l : I × Fin 4) z, b (.inr l) (s (.inr l) (a (.inr l) (u l z))) =
          β l.2 (b (.inl l.1) (s (.inl l.1) (a (.inl l.1) z))) := by
  obtain ⟨b, hb, tag⟩ := firstPeriodTagFamily (I := I) (C := C)
    (fun i => (D i).toAffine.Point) src q (fun l => β l.2) h
  exact ⟨b, hb, firstPeriodMarkBridge B E D a b u φ q β r hr chart comm tag⟩

#print axioms firstPeriodTagMarkBridge
end Q484.MixedSlots
