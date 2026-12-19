import Q484.Spectral.SJBoundaryN7
namespace Q484.Spectral
open scoped Classical

def sjFiniteTargetsN7 : Set ImageTarget :=
  {T | T ∈ n6CompleteTargets ∧ Finite T.Y}

theorem sjFluxN7 (extension : n6SpectralExtension sjFiniteTargetsN7 n6CatTargets)
    (boundary : n6PricedBoundary {T | T.ordinary}) :
    unitTerminalFlux n6CatTargets := by
  refine n6FluxRepresentatives n6CompleteTargets n6CatTargets ?_
    (n6FluxBoundary (n6PriceBoundary (fun T ht => (n6CompleteData T ht).full)
      (sjBoundaryN7 boundary)))
  intro T ht S _ q
  obtain ⟨m,_,hne,hd⟩ := ht.2
  letI : MetricSpace T.Y := m
  let A : Set T.Y := insert hne.some (Set.range q)
  letI : Finite ↥A := ((Set.finite_range q).insert hne.some).to_subtype
  haveI : Nonempty ↥A := ⟨⟨hne.some,Set.mem_insert _ _⟩⟩
  let p : S → ↥A := fun i => ⟨q i,Set.mem_insert_of_mem _ ⟨i,rfl⟩⟩
  have sep (a b : ↥A) (e : T.dist a.val b.val = 0) : a = b :=
    Subtype.ext (dist_eq_zero.mp ((hd _ _).symm.trans e))
  obtain ⟨U,hu,e,iso,prices⟩ := extension (sjPullN7 T (Subtype.val : ↥A → T.Y))
    ⟨sjFiniteCompleteN7 ht.1 _ sep, ‹Finite ↥A›⟩
  refine ⟨U, hu, e ∘ p, fun i j => iso (p i) (p j), ?_⟩
  intro D fin V hv
  exact @prices S _ p D fin V hv

#print axioms sjFluxN7
end Q484.Spectral
