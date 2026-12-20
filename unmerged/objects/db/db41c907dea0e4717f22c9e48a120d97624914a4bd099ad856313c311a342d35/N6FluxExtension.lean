import Q484.HeightFull.N6FluxRepresentatives

namespace Q484.Spectral

/-- ATG Proposition 3.3 on the chosen families. The same embedding works
for every placed tensor, including placements with repeated points. -/
def n6SpectralExtension (complete geodesic : Set ImageTarget) : Prop :=
  ∀ T ∈ complete, ∃ U ∈ geodesic, ∃ e : T.Y ↪ U.Y,
    (∀ x y, U.dist (e x) (e y) = T.dist x y) ∧
    ∀ (S : Type) [Fintype S] (q : S → T.Y)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        V ≠ 0 → U.cost S (e ∘ q) D V = T.cost S q D V

theorem n6FluxExtension (complete geodesic : Set ImageTarget)
    (extension : n6SpectralExtension complete geodesic)
    (flux : unitTerminalFlux complete) : unitTerminalFlux geodesic := by
  refine n6FluxRepresentatives complete geodesic ?_ flux
  intro T hT S _ q
  obtain ⟨U, hU, e, dist, cost⟩ := extension T hT
  refine ⟨U, hU, e ∘ q, fun i j => dist (q i) (q j), ?_⟩
  intro D fin V hV
  exact @cost S _ q D fin V hV

#print axioms n6FluxExtension
end Q484.Spectral
