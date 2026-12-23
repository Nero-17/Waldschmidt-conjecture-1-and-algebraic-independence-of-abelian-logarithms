import JMapSevenN6Cutoff

namespace Q484.Projection

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem n6DbarTSupportSubset (g : V → ℂ) (w : V) :
    tsupport (fun x => n6Dbar g x w) ⊆ tsupport g := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  change n6Dbar g x w ≠ 0 at hx
  by_contra h
  have zero : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport ℝ h
  exact hx (by simp [n6Dbar, zero, n6Anti])

/- N6Kodaira, TeX 854. For pairD localization take g to be the
compactly supported chart factor and w the frame direction. Supply
the local derivative identity on Ω and the exterior zero formula for
the actual extension h, together with the chart support of g. -/
theorem n6AtlasLocalDerivativeSupport (g : V → ℂ) (w : V) (Ω : Set V)
    (h : V → ℂ) (inside : ∀ x ∈ Ω, h x = n6Dbar g x w)
    (outside : ∀ x ∉ Ω, h x = 0)
    (compact : HasCompactSupport g) (sub : tsupport g ⊆ Ω) :
    HasCompactSupport h ∧ tsupport h ⊆ Ω := by
  have inc : Function.support h ⊆ Function.support (fun x => n6Dbar g x w) := by
    intro x hx
    change h x ≠ 0 at hx
    have mem : x ∈ Ω := by
      by_contra hn
      exact hx (outside x hn)
    change n6Dbar g x w ≠ 0
    rwa [← inside x mem]
  have bound : tsupport h ⊆ tsupport g :=
    (closure_mono inc).trans (n6DbarTSupportSubset g w)
  exact ⟨IsCompact.of_isClosed_subset compact isClosed_closure bound, bound.trans sub⟩

#print axioms n6DbarTSupportSubset
#print axioms n6AtlasLocalDerivativeSupport
end Q484.Projection
