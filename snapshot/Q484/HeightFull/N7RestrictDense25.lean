import Q484.HeightFull.N7RestrictInj24

namespace Q484.HeightFull

theorem n7RestrictDense25 {B C : Type} [CommRing B] [IsDomain B] [CommRing C]
    (r : B →+* C) (u : B) (hu : u ≠ 0)
    (chart : (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum B)) ⊆
      Set.range (PrimeSpectrum.comap r)) :
    DenseRange (PrimeSpectrum.comap r) := by
  have h : (⊥ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen u := by
    change u ∉ (⊥ : Ideal B)
    simpa only [Ideal.mem_bot] using hu
  have d : Dense (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum B)) :=
    (PrimeSpectrum.basicOpen u).isOpen.dense ⟨_,h⟩
  intro x
  exact closure_mono chart (d x)

theorem n7OriginChartOpen25 {B C F : Type} [CommRing B] [IsDomain B]
    [CommRing C] [Field F] (r : B →+* C) (j : C →+* F) (s : F)
    (hj : Function.Injective j) (u : B) (coord : j (r u) = s)
    (chart : (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum B)) ⊆
      Set.range (PrimeSpectrum.comap r))
    (hs : s ≠ 0) (inv : ∃ y, j y = s⁻¹)
    (clear : ∀ x : C, ∃ n : ℕ, ∃ b : B, j x * s ^ n = j (r b)) :
    ∃ (_ : Algebra B C) (v : B), IsLocalization.Away v C ∧
      (∀ f, algebraMap B C f = r f) ∧ j (r v) = s := by
  have hu : u ≠ 0 := by
    intro h
    exact hs (by rw [← coord,h,map_zero,map_zero])
  exact n7OriginChartDense24 r j s hj (n7RestrictDense25 r u hu chart)
    ⟨u,coord⟩ hs inv clear

#print axioms n7OriginChartOpen25
end Q484.HeightFull
