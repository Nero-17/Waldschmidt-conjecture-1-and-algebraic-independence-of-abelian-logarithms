import Q484.MixedSlots.FirstPeriodExpNeighborhood

namespace Q484.MixedSlots
open Filter Topology

theorem firstPeriodPostCompat {D G T V Y A : Type}
    [AddCommGroup D] [AddCommGroup G] [AddCommGroup T] [AddCommGroup V]
    [AddCommGroup Y] [AddCommGroup A]
    (H : AddSubgroup D) (ι : D →+ G) (inj : Function.Injective ι)
    (L' : PeriodPair) (ex : ℂ →+ G) (sur : Function.Surjective ex)
    (wide : ∀ z, ex z ∈ H.map ι ↔ z ∈ L'.lattice)
    (et : ℂ →+ T) (sur' : Function.Surjective et)
    (ker' : ∀ z, et z = 0 ↔ z ∈ L'.lattice)
    (ρ : V →+ T) (φ : D →+ V) (compat : ∀ P z, ex z = ι P → et z = ρ (φ P))
    (ey : ℂ →+ Y) (vc : T →+ Y) (a : ℂ) (g : ℂ → ℂ)
    (dg : HasDerivAt g a 0) (double : ∀ᶠ z in 𝓝 (0 : ℂ), g (z+z) = g z + g z)
    (lift : ∀ᶠ z in 𝓝 (0 : ℂ), vc (et z) = ey (g z))
    (j : A →+ Y) (u : D →+ A) (v : V ≃+ A)
    (factor : ∀ x, u x = v (φ x)) (base : ∀ y, j (v y) = vc (ρ y)) :
    ∃ q : G →+ T, q.ker = H.map ι ∧
      (∀ x, j (u x) = (vc.comp q) (ι x)) ∧
      (∀ z, (vc.comp q) (ex z) = ey (a*z)) ∧
      ∀ x z, ex z = ι x → j (u x) = ey (a*z) := by
  obtain ⟨q,hk,hc,_,hu⟩ := firstPeriodExpNeighborhood H ι inj L' ex sur wide
    et sur' ker' ρ φ compat ey vc a g dg double lift
  have same (x : D) : j (u x) = (vc.comp q) (ι x) := by
    rw [factor,base]
    exact congrArg vc (congrArg (fun f : D →+ T => f x) hc.symm)
  refine ⟨q,hk,same,hu,?_⟩
  intro x z hz
  rw [same,← hz,hu]

#print axioms firstPeriodPostCompat
end Q484.MixedSlots
