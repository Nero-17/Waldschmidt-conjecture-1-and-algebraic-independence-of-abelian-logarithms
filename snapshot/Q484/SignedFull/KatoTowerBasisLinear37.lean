import Q484.SignedFull.KatoTowerLinear36
import Q484.SignedFull.KatoTateFinite29

namespace Q484.Signed
open Q484.Height

theorem katoTowerBasisLinear37 (p : ℕ) [Fact p.Prime] {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    (basis : ∀ n : ℕ, killedBy (p^n) E ≃+ ZMod (p^n) × ZMod (p^n))
    {G : ℕ → Type*} [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
    [∀ n, DistribMulAction (G n) (katoTateActual28 p E)]
    [∀ n, ContinuousSMul (G n) (katoTateActual28 p E)]
    (d : ∀ n, katoHOne22 (G (n+1)) (katoTateActual28 p E) →+
      katoHOne22 (G n) (katoTateActual28 p E))
    [Module ℤ_[p] (katoCompatible22 (A := fun n =>
      katoHOne22 (G n) (katoTateActual28 p E)) d)]
    {B : Type*} [AddCommGroup B] [Module ℤ_[p] B]
    (f : B →+ katoCompatible22 (A := fun n =>
      katoHOne22 (G n) (katoTateActual28 p E)) d)
    (a : ℤ_[p]) (x : B) : f (a • x) = a • f x := by
  letI : CompactSpace (katoTateActual28 p E) := katoTateBasisCompact29 p basis
  exact katoTowerLinear36 p (E := E) (G := G) d f a x

#print axioms katoTowerBasisLinear37
end Q484.Signed
