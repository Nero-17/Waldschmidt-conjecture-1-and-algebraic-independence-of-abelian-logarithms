import Q484.SignedFull.KatoPointLinear36
import Q484.SignedFull.KatoSeparated28

namespace Q484.Signed
open Q484.Height

variable (p : ℕ) [Fact p.Prime] {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [CompactSpace (katoTateActual28 p E)]

theorem katoTowerLinear36 {G : ℕ → Type*}
    [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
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
  have sep := katoCompatibleSeparated28 p
    (A := fun n => katoHOne22 (G n) (katoTateActual28 p E)) d
    (fun n => katoHOneSeparated28 p (G n) (M := ↥(katoTateActual28 p E))
      (katoPointSeparated34 p))
  exact (katoLinear28 (p := p) f sep).map_smul a x

#print axioms katoTowerLinear36
end Q484.Signed
