import JMapBridgeN6AtlasBumpPartition
import JMapBridgeN6AtlasCompactPull

namespace Q484.PackSeven

/- N6Kodaira, TeX 854. At n6AtlasAdjoint use the two clauses below as
   compact and support. Supply the actual bumps with their positive cover
   and compact supports, and the charts and inverses on their domains.
   Obtain act by specializing the frame multiplication rule to k = l,
   and outside from the chosen zero extensions. -/
theorem n6AtlasNormalizedSupport {X V α E : Type*} [TopologicalSpace X]
    [TopologicalSpace V] [T2Space V] [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : α → X → ℝ) (hn : ∀ k x, 0 ≤ ρ k x) (hp : ∀ x, ∃ k, 0 < ρ k x)
    (U : α → Set X) (Ω : α → Set V)
    (compact : ∀ k, HasCompactSupport (ρ k)) (inside : ∀ k, tsupport (ρ k) ⊆ U k)
    (e : α → X → V) (p : α → V → X)
    (he : ∀ k, ContinuousOn (e k) (U k))
    (maps : ∀ k, Set.MapsTo (e k) (U k) (Ω k))
    (back : ∀ k, Set.MapsTo (p k) (Ω k) (U k))
    (inv : ∀ k y, y ∈ Ω k → e k (p k y) = y)
    (F : α → E →ₗ[ℝ] (V → ℂ)) (L : α → E →ₗ[ℝ] E) :
    let χ := fun k x => ρ k x / ∑ i, ρ i x
    (∀ k u y, y ∈ Ω k → F k (L k u) y = (χ k (p k y) : ℂ) * F k u y) →
    (∀ k u y, y ∉ Ω k → F k (L k u) y = 0) →
    (∀ k u, HasCompactSupport (F k (L k u))) ∧
    (∀ k u, tsupport (F k (L k u)) ⊆ Ω k) := by
  intro χ act outside
  have both (k : α) (u : E) :
      HasCompactSupport (F k (L k u)) ∧ tsupport (F k (L k u)) ⊆ Ω k := by
    have eq : tsupport (χ k) = tsupport (ρ k) := n6AtlasBumpPartitionSupport ρ hn hp k
    have hc : IsCompact (tsupport (χ k)) := eq.symm ▸ (compact k).isCompact
    have hi : tsupport (χ k) ⊆ U k := by rw [eq]; exact inside k
    refine Q484.Projection.n6AtlasCompactPull (U k) (Ω k) (e k) (he k) (maps k)
      (χ k) hc hi (F k (L k u)) ?_
    intro y hy
    have mem : y ∈ Ω k := by
      by_contra h
      exact hy (outside k u y h)
    refine ⟨p k y, back k mem, inv k y mem, ?_⟩
    intro hz
    apply hy
    rw [act k u y mem, hz, Complex.ofReal_zero, zero_mul]
  exact ⟨fun k u => (both k u).1, fun k u => (both k u).2⟩

#print axioms n6AtlasNormalizedSupport
end Q484.PackSeven
