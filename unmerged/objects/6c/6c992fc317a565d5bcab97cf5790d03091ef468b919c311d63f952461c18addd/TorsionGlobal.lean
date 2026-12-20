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
  let U := X.affineCover.pullback₁ (pullback.fst f s)
  refine openEmbeddingDimension (Y := fun i => ↥(U.X i))
    (fun i => (U.f i).base) (fun i => (U.f i).isOpenEmbedding)
    ?_ ?_
  · intro x
    have hx : x ∈ ⨆ i, (U.f i).opensRange := by
      rw [U.iSup_opensRange]
      exact Set.mem_univ _
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, hi⟩
  intro i
  let e : U.X i ≅ pullback (X.affineCover.f i ≫ f) s :=
    pullbackSymmetry (pullback.fst f s) (X.affineCover.f i) ≪≫
      pullbackRightPullbackFstIso f s (X.affineCover.f i)
  refine (Scheme.homeoOfIso e).isInducing.topologicalKrullDim_le.trans ?_
  refine (fwAffineDimension (X.affineCover.f i ≫ f) s).trans ?_
  exact (X.affineCover.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

end Q484.Local
