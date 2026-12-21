import JACTorNonzero
import Mathlib

namespace Q484.Local

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Module.Finite R S]

theorem fwFiniteAlgebraClosed (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] :
    IsClosedMap (PrimeSpectrum.comap (algebraMap R S)) := by
  apply PrimeSpectrum.isClosedMap_comap_of_isIntegral
  intro x
  exact Algebra.IsIntegral.isIntegral (R := R) x

-- Lines 2823–2825. Finiteness suffices here, with no flatness or rank input.
theorem fwFiniteSpecialOperations [IsLocalRing R] [Algebra R T] [Module.Finite R T]
    {Y : Type*} [TopologicalSpace Y] {H : Set Y} (ho : IsOpen H)
    {unit : PrimeSpectrum R → Y} {inv : PrimeSpectrum S → Y}
    {add : PrimeSpectrum T → Y}
    (hu : Continuous unit) (hv : Continuous inv) (ha : Continuous add)
    (hu₀ : unit (IsLocalRing.closedPoint R) ∈ H)
    (hv₀ : ∀ x, PrimeSpectrum.comap (algebraMap R S) x = IsLocalRing.closedPoint R →
      inv x ∈ H)
    (ha₀ : ∀ p, PrimeSpectrum.comap (algebraMap R T) p = IsLocalRing.closedPoint R →
      add p ∈ H) :
    (∀ b, unit b ∈ H) ∧ (∀ x, inv x ∈ H) ∧ (∀ p, add p ∈ H) := by
  refine ⟨fun b => (IsLocalRing.specializes_closedPoint b).mem_open
    (ho.preimage hu) hu₀, ?_⟩
  exact fwSpecialInverseAddition (fwFiniteAlgebraClosed R S) (fwFiniteAlgebraClosed R T)
    fwLocalClosedPoint ho hv ha hv₀ ha₀

end Q484.Local
