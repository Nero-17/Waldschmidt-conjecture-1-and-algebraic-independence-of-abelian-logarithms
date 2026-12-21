import Q484.Spectral.LastFactor
import Q484.Spectral.PlacedInstance
namespace Q484.Spectral
open scoped Classical
theorem actualNodeLast29 {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]
    (hs : 0 < s) (Q : OrdinarySystem (ExtendedSites s))
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ) :
    Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      Q.placed (lastPlace hs) (lastDim C H (EndIndex s d)) (contractSites (lastMaps L) lastWires) := by
  rw [← lastFactorRestriction hs M R L]
  exact Q.placeExplicit _ _ _ _ _
#print axioms actualNodeLast29
end Q484.Spectral
