import Q484.Spectral.EndpointFactor
import Q484.Spectral.OrdinarySystem

namespace Q484.Unnumbered20
open Q484.Spectral
open scoped Classical

/-- The first endpoint is supported at one site, so its estimate holds
for any ordinary system on the extended sites, even at scale zero. -/
theorem normal_first {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]
    (G : OrdinarySystem (ExtendedSites s))
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ) :
    G.value (transferInput s d C H) (chainFactor M R L (.inr false)) ≤ 1 :=
  endpointFactorCost M R L (G.value (transferInput s d C H)) (G.value (fun _ => Unit))
    (G.mono _ _) (G.unit 1 one_ne_zero)

#print axioms normal_first
end Q484.Unnumbered20
