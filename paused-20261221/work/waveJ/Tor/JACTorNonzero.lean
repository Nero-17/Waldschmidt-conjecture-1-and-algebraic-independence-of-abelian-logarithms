import JABTorNonzero
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace Q484.Local

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem fwLocalClosedPoint (C : Set (PrimeSpectrum R)) (hc : IsClosed C)
    (hne : C.Nonempty) : IsLocalRing.closedPoint R ∈ C := by
  obtain ⟨x, hx⟩ := hne
  exact (IsLocalRing.specializes_closedPoint x).mem_closed hc hx

-- Q484, lines 2823–2825. S and T are the coordinate rings of the
-- lifted component and of its fibre square, respectively.
theorem fwLocalSpecialOperations {S T Y : Type*} [CommRing S] [CommRing T]
    [TopologicalSpace Y] (i : R →+* S) (j : R →+* T)
    (hi : i.IsIntegral) (hj : j.IsIntegral)
    {H : Set Y} (ho : IsOpen H)
    {unit : PrimeSpectrum R → Y} {inv : PrimeSpectrum S → Y}
    {add : PrimeSpectrum T → Y}
    (hu : Continuous unit) (hv : Continuous inv) (ha : Continuous add)
    (hu₀ : unit (IsLocalRing.closedPoint R) ∈ H)
    (hv₀ : ∀ x, PrimeSpectrum.comap i x = IsLocalRing.closedPoint R → inv x ∈ H)
    (ha₀ : ∀ p, PrimeSpectrum.comap j p = IsLocalRing.closedPoint R → add p ∈ H) :
    (∀ b, unit b ∈ H) ∧ (∀ x, inv x ∈ H) ∧ (∀ p, add p ∈ H) := by
  refine ⟨fun b => (IsLocalRing.specializes_closedPoint b).mem_open
    (ho.preimage hu) hu₀, ?_⟩
  exact fwSpecialInverseAddition (PrimeSpectrum.isClosedMap_comap_of_isIntegral i hi)
    (PrimeSpectrum.isClosedMap_comap_of_isIntegral j hj)
    fwLocalClosedPoint ho hv ha hv₀ ha₀

end Q484.Local
