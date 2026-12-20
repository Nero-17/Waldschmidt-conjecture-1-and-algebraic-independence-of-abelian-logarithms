import Q484.Spectral.UnitTerminalFlux

namespace Q484.Spectral
open Filter Q484.Tensor
attribute [local instance] FixedPorts.positive LatticePorts.positive
open scoped Classical

/-- Restrict the boundary tests to complete geodesic extensions.  The extension
is allowed to depend on the finite placement, but preserves all its costs. -/
theorem n6FluxRepresentatives (complete geodesic : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ geodesic, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (flux : unitTerminalFlux complete) : unitTerminalFlux geodesic := by
  intro r _ J _ P x origin i δ hδ H hi hv hc N h rate cost C seq
  apply flux P x origin i hδ H hi hv hc N h rate cost C
  obtain ⟨hN,hNt,hrt,hht,he⟩ := seq
  refine ⟨hN,hNt,hrt,hht,?_⟩
  filter_upwards [he] with R hR
  obtain ⟨hr,hcst,hbits,Y,V,hY,hV,hsign,hbij,happrox,hcost⟩ := hR
  refine ⟨hr,hcst,hbits,Y,V,hY,hV,hsign,hbij,happrox,?_⟩
  intro T ht q short
  obtain ⟨U,hu,p,hp,values⟩ := extend T ht _ q
  refine le_trans (le_of_eq (Eq.symm (@values _ _ V hV))) ?_
  exact hcost U hu p (fun a b => (hp a b).le.trans (short a b))

#print axioms n6FluxRepresentatives
end Q484.Spectral

