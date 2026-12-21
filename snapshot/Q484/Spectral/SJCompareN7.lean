import Q484.Spectral.SJTriangleN7
import Q484.Spectral.SJPlaneN7
import Q484.Spectral.SJTestN7
import Q484.Spectral.SJFinalN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor

theorem firstSpectrumComparisonN7
    (geometry : ∀ T ∈ sjFiniteTargetsN7, ∀ [Fintype T.Y],
      ∃ U ∈ n6CompleteTargets, sjTriangleN7 U ∧ ∃ e : T.Y ↪ U.Y,
      ∀ (D : T.Y → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        V ≠ 0 → U.cost T.Y e D V = T.cost T.Y id D V)
    (flux : sjATG71N7 n6CompleteTargets)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw) :
    fixedTerminalFlux ordinaryTargets ∧ ∃ cost, (probeEuclideanTarget cost).ordinary := by
  obtain ⟨raw,h⟩ := plane
  have ord : n6CatTargets ⊆ ordinaryTargets := by
    intro U hu
    obtain ⟨m,hcomplete,hne,metric,geo⟩ := hu.2
    exact ⟨hu.1, Q484.Unnumbered.planeExtensionN6 U metric (Q484.Unnumbered.catPlaneN6 geo)⟩
  have ext := sjFullExtensionN7 (sjComparisonExtensionN7 geometry)
  have pass : unitTerminalFlux n6CompleteTargets :=
    n6FluxBoundary (n6PriceBoundary (fun T ht => (n6CompleteData T ht).full)
      (sjBoundaryOfATG71N7 flux))
  have via : unitTerminalFlux n6CatTargets := by
    refine n6FluxRepresentatives n6CompleteTargets n6CatTargets ?_ pass
    intro T ht S _ q
    obtain ⟨m,_,hne,hd⟩ := ht.2
    letI : MetricSpace T.Y := m
    let A : Set T.Y := insert hne.some (Set.range q)
    letI : Finite ↥A := ((Set.finite_range q).insert hne.some).to_subtype
    haveI : Nonempty ↥A := ⟨⟨hne.some,Set.mem_insert _ _⟩⟩
    let p : S → ↥A := fun i => ⟨q i,Set.mem_insert_of_mem _ ⟨i,rfl⟩⟩
    have sep (a b : ↥A) (e : T.dist a.val b.val = 0) : a = b :=
      Subtype.ext (dist_eq_zero.mp ((hd _ _).symm.trans e))
    obtain ⟨U,hu,e,iso,prices⟩ := ext (sjPullN7 T (Subtype.val : ↥A → T.Y))
      ⟨sjFiniteCompleteN7 ht.1 _ sep, ‹Finite ↥A›⟩
    refine ⟨U, hu, e ∘ p, fun i j => iso (p i) (p j), ?_⟩
    intro D fin V hv
    exact @prices S _ p D fin V hv
  exact spectralInputs_of_unit n6CatTargets ord via
    ⟨probeEuclideanTarget (sjZeroCostN7 raw),sjPlaneOrdN7 h,id,fun _ _ => rfl⟩

#print axioms firstSpectrumComparisonN7
end Q484.Crystal.NeroFirstCopy
