import Q484.HeightFull.N7OriginChart23

namespace Q484.HeightFull

theorem n7RestrictInj24 {B C : Type} [CommRing B] [IsDomain B] [CommRing C]
    (r : B →+* C) (dense : DenseRange (PrimeSpectrum.comap r)) :
    Function.Injective r := by
  intro a b hab
  by_contra h
  let U := PrimeSpectrum.basicOpen (a - b)
  have hU : (⊥ : PrimeSpectrum B) ∈ U := by
    change a - b ∉ (⊥ : Ideal B)
    simpa only [Ideal.mem_bot] using sub_ne_zero.mpr h
  obtain ⟨_,hx,⟨x,rfl⟩⟩ :=
    mem_closure_iff.mp (dense (⊥ : PrimeSpectrum B)) (U : Set (PrimeSpectrum B)) U.isOpen hU
  change r (a - b) ∉ x.asIdeal at hx
  exact hx (by rw [map_sub,hab,sub_self]; exact x.asIdeal.zero_mem)

theorem n7OriginChartDense24 {B C F : Type} [CommRing B] [IsDomain B]
    [CommRing C] [Field F] (r : B →+* C) (j : C →+* F) (s : F)
    (hj : Function.Injective j) (dense : DenseRange (PrimeSpectrum.comap r))
    (coord : ∃ u, j (r u) = s) (hs : s ≠ 0) (inv : ∃ y, j y = s⁻¹)
    (clear : ∀ x : C, ∃ n : ℕ, ∃ b : B, j x * s ^ n = j (r b)) :
    ∃ (_ : Algebra B C) (u : B), IsLocalization.Away u C ∧
      (∀ f, algebraMap B C f = r f) ∧ j (r u) = s :=
  n7OriginChart23 r j s hj (n7RestrictInj24 r dense) coord hs inv clear

#print axioms n7OriginChartDense24
end Q484.HeightFull
