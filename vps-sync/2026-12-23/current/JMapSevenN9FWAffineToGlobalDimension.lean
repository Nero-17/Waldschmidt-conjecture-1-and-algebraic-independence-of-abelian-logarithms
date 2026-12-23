import Q484.Local.OpenDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Order TopologicalSpace Topology
namespace Q484.Local
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- The affine estimate is needed only for the same base arrow and the
restrictions of the structure morphism to the affine cover. -/
theorem n9FWAffineToGlobalDimension {K L : Type u} [Field K] [Field L]
    (s : Spec (.of L) ⟶ Spec (.of K))
    (fwAffineDimension : ∀ (Y : Scheme.{u}) [IsAffine Y] (g : Y ⟶ Spec (.of K))
      [LocallyOfFiniteType g], topologicalKrullDim ↥(pullback g s : Scheme.{u}) ≤ topologicalKrullDim Y)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    topologicalKrullDim ↥(pullback f s : Scheme.{u}) ≤ topologicalKrullDim X := by
  let U := X.affineCover.pullback₂ (pullback.fst f s)
  refine openEmbeddingDimension (X := ↥(pullback f s : Scheme.{u}))
    (Y := fun i : U.I₀ => ↥(U.X i))
    (fun i => ⇑(U.f i)) (fun i => (U.f i).isOpenEmbedding) ?_ ?_
  · intro x
    have hx : x ∈ (⨆ i : U.I₀, (U.f i).opensRange) := by
      rw [Scheme.OpenCover.iSup_opensRange U]
      exact Set.mem_univ x
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i,Scheme.Hom.mem_opensRange.mp hi⟩
  · intro i
    change topologicalKrullDim ↥(pullback (X.affineCover.f i) (pullback.fst f s) : Scheme.{u}) ≤
      topologicalKrullDim X
    let e := pullbackRightPullbackFstIso f s (X.affineCover.f i)
    calc
      _ ≤ topologicalKrullDim ↥(pullback (X.affineCover.f i ≫ f) s : Scheme.{u}) :=
        e.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le
      _ ≤ topologicalKrullDim (X.affineCover.X i) :=
        fwAffineDimension (X.affineCover.X i) (X.affineCover.f i ≫ f)
      _ ≤ topologicalKrullDim X :=
        (X.affineCover.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

#print axioms n9FWAffineToGlobalDimension
end Q484.Local
