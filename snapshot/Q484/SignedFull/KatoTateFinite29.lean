import Q484.SignedFull.KatoTateCompact28

namespace Q484.Signed
open Q484.Height

theorem katoTateFinite29 (p : ℕ) [Fact p.Prime] {E : Type*} [AddCommGroup E]
    (basis : ∀ n : ℕ, killedBy (p ^ n) E ≃+ ZMod (p ^ n) × ZMod (p ^ n))
    (n : ℕ) : Finite (killedBy (p ^ n) E) := by
  letI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_injective (basis n) (basis n).injective

theorem katoTateBasisCompact29 (p : ℕ) [Fact p.Prime] {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    (basis : ∀ n : ℕ, killedBy (p ^ n) E ≃+ ZMod (p ^ n) × ZMod (p ^ n)) :
    CompactSpace (katoTateActual28 p E) := by
  letI : ∀ n : ℕ, Finite (killedBy (p ^ n) E) := katoTateFinite29 p basis
  exact katoTateCompact28 p E

#print axioms katoTateBasisCompact29
end Q484.Signed
