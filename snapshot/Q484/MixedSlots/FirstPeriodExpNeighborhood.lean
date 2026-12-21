import Q484.CrystalFull.Deuring72VeluQuotient
import Q484.Crystal.ExceptionNeroFirstPeriodUniformInput

namespace Q484.MixedSlots
open Filter Topology Q484.Crystal.NeroFirstCopy

theorem firstPeriodExpNeighborhood {D G T V Y : Type}
    [AddCommGroup D] [AddCommGroup G] [AddCommGroup T] [AddCommGroup V] [AddCommGroup Y]
    (H : AddSubgroup D) (ι : D →+ G) (inj : Function.Injective ι)
    (L' : PeriodPair) (ex : ℂ →+ G) (sur : Function.Surjective ex)
    (wide : ∀ z, ex z ∈ H.map ι ↔ z ∈ L'.lattice)
    (et : ℂ →+ T) (sur' : Function.Surjective et)
    (ker' : ∀ z, et z = 0 ↔ z ∈ L'.lattice)
    (ρ : V →+ T) (φ : D →+ V) (compat : ∀ P z, ex z = ι P → et z = ρ (φ P))
    (ey : ℂ →+ Y) (vc : T →+ Y) (a : ℂ) (g : ℂ → ℂ)
    (dg : HasDerivAt g a 0) (double : ∀ᶠ z in 𝓝 (0 : ℂ), g (z+z) = g z + g z)
    (lift : ∀ᶠ z in 𝓝 (0 : ℂ), vc (et z) = ey (g z)) :
    ∃ q : G →+ T, q.ker = H.map ι ∧ q.comp ι = ρ.comp φ ∧
      (∀ z, q (ex z) = et z) ∧ ∀ z, (vc.comp q) (ex z) = ey (a*z) := by
  obtain ⟨q,_,hq,hk,_⟩ := Q484.CrystalFull.deuring72_velu_quotient
    H ι inj L' ex sur wide et sur' ker'
  refine ⟨q,hk,?_,hq,?_⟩
  · ext P
    obtain ⟨z,hz⟩ := sur (ι P)
    exact (congrArg q hz.symm).trans ((hq z).trans (compat P z hz))
  · intro z
    exact (congrArg vc (hq z)).trans (firstPeriodUniformInput et ey vc a g dg double lift z)

#print axioms firstPeriodExpNeighborhood
end Q484.MixedSlots
