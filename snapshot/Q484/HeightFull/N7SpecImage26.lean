import Q484.HeightFull.N7RestrictDense25
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace Q484.HeightFull

theorem n7SpecImage26 {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
    [Algebra B D] (u : B) [IsLocalization.Away u D]
    (r : B →+* C) (t : C →+* D) (factor : t.comp r = algebraMap B D) :
    (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum B)) ⊆
      Set.range (PrimeSpectrum.comap r) := by
  rw [← PrimeSpectrum.localization_away_comap_range D u, ← factor]
  rintro _ ⟨x,rfl⟩
  exact ⟨PrimeSpectrum.comap t x,rfl⟩

theorem n7OriginChartFactor26 {B C D F : Type} [CommRing B] [IsDomain B]
    [CommRing C] [CommRing D] [Algebra B D] [Field F]
    (r : B →+* C) (j : C →+* F) (s : F)
    (hj : Function.Injective j) (u : B) [IsLocalization.Away u D]
    (t : C →+* D) (factor : t.comp r = algebraMap B D)
    (coord : j (r u) = s) (hs : s ≠ 0) (inv : ∃ y, j y = s⁻¹)
    (clear : ∀ x : C, ∃ n : ℕ, ∃ b : B, j x * s ^ n = j (r b)) :
    ∃ (_ : Algebra B C) (v : B), IsLocalization.Away v C ∧
      (∀ f, algebraMap B C f = r f) ∧ j (r v) = s :=
  n7OriginChartOpen25 r j s hj u coord (n7SpecImage26 u r t factor) hs inv clear

#print axioms n7OriginChartFactor26
end Q484.HeightFull
