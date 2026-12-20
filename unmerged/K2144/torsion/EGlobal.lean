import Q484.Refs25.TorsionDimension
import Q484.Local.OpenDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Local

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem fwGlobalDimension {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) (s : Spec (.of L) ⟶ Spec (.of K))
    [LocallyOfFiniteType f] :
    topologicalKrullDim (pullback f s : Scheme.{0}) ≤ topologicalKrullDim X := by
  refine openEmbeddingDimension
    (Y := fun i => ↥(pullback (X.affineCover.f i) (pullback.fst f s) : Scheme.{0}))
    (fun i => (pullback.snd (X.affineCover.f i) (pullback.fst f s)).base)
    (fun i => (pullback.snd (X.affineCover.f i) (pullback.fst f s)).isOpenEmbedding) ?_ ?_
  · intro x
    have hx : (pullback.fst f s) x ∈ ⨆ i, (X.affineCover.f i).opensRange := by
      rw [Scheme.OpenCover.iSup_opensRange X.affineCover]
      exact Set.mem_univ _
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨y, hy⟩ := show (pullback.fst f s) x ∈ Set.range (X.affineCover.f i) from hi
    obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := X.affineCover.f i) (g := pullback.fst f s) y x hy
    exact ⟨i, z, hz⟩
  intro i
  let e := pullbackRightPullbackFstIso f s (X.affineCover.f i)
  refine (Scheme.homeoOfIso e).isInducing.topologicalKrullDim_le.trans ?_
  refine (fwAffineDimension (X.affineCover.f i ≫ f) s).trans ?_
  exact (X.affineCover.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

end Q484.Local

