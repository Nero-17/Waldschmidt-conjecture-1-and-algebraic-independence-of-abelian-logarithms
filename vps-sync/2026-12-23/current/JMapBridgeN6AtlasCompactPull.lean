import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Complex.Basic

namespace Q484.Projection

/- N6Kodaira, TeX 854. Use the two conclusions for compact and support
in n6AtlasAdjoint. The actual chart and partition function supply he,
maps, compact and inside. Derive hlift from the local product formula and
zero extension outside the chart before applying this lemma. -/
theorem n6AtlasCompactPull {X V : Type*} [TopologicalSpace X]
    [TopologicalSpace V] [T2Space V] (U : Set X) (Ω : Set V)
    (e : X → V) (he : ContinuousOn e U) (maps : Set.MapsTo e U Ω)
    (χ : X → ℝ) (compact : HasCompactSupport χ) (inside : tsupport χ ⊆ U)
    (g : V → ℂ) (hlift : ∀ y, g y ≠ 0 → ∃ x ∈ U, e x = y ∧ χ x ≠ 0) :
    HasCompactSupport g ∧ tsupport g ⊆ Ω := by
  have hk : IsCompact (e '' tsupport χ) :=
    compact.isCompact.image_of_continuousOn (he.mono inside)
  have hs : Function.support g ⊆ e '' tsupport χ := by
    intro y hy
    obtain ⟨x, _, hxy, hx⟩ := hlift y hy
    exact ⟨x, subset_tsupport χ hx, hxy⟩
  have ht : tsupport g ⊆ e '' tsupport χ := closure_minimal hs hk.isClosed
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport g) ht, ht.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact maps (inside hx)

#print axioms n6AtlasCompactPull
end Q484.Projection
