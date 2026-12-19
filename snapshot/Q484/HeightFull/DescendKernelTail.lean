import Q484.HeightFull.DescendKernelTransport
import Q484.HeightFull.DescendKernelGeometry
import Q484.HeightFull.ActionRankFlatProducts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 180000

theorem descendKernelTail {K J : Type} [Field K] [NumberField K] [Finite J]
    (i : actionRankIndex K) {X Y : Over (Spec (.of (actionRankRing i)))}
    [IsSeparated Y.hom] (π : X ⟶ Y) [Flat π.left] [IsSeparated π.left]
    [QuasiCompact π.left] [LocallyOfFiniteType π.left]
    (incl : schemeTorus (actionRankRing i) J ⟶ X) (o : Over.mk (𝟙 _) ⟶ Y)
    (ker : let F := Over.pullback (descendTailBase i)
           IsPullback (F.map incl) (F.map (lineBase _)) (F.map π) (F.map o)) :
    ∀ᶠ j in atTop, let F := Over.pullback (descendNext i j)
      IsPullback (F.map incl) (F.map (lineBase _)) (F.map π) (F.map o) := by
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  obtain ⟨noeth,_,_⟩ := actionRankBaseRing (actionRankDen i) (actionRankDen_ne i)
    (actionRankRing i) (actionRankIn_base i)
  obtain ⟨hf,hq,hs,ht⟩ := descendKernelGeometry π o
  have hc := QuasiCompact.compactSpace_of_compactSpace (pullback π o).hom
  have hn := LocallyOfFiniteType.isLocallyNoetherian (pullback π o).hom
  have : Flat (Over.mk (𝟙 (Spec (.of (actionRankRing i))))).hom := by
    change Flat (𝟙 (Spec (.of (actionRankRing i))))
    infer_instance
  have hflat := (actionRankFlatProducts (Over.mk (𝟙 (Spec (.of (actionRankRing i))))) J).2.2
  have hsep : IsSeparated (schemeTorus (actionRankRing i) J).hom := by
    change IsSeparated (Spec.map (CommRingCat.ofHom
      (algebraMap (actionRankRing i) (torusRing (actionRankRing i) J))))
    infer_instance
  have hfp : LocallyOfFinitePresentation (schemeTorus (actionRankRing i) J).hom := by
    apply LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap (actionRankRing i) (torusRing (actionRankRing i) J))))
    apply HasRingHomProperty.Spec_iff.mpr
    change (algebraMap (actionRankRing i) (torusRing (actionRankRing i) J)).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine descendKernelTransport i π incl o ?_ ker
  apply descendOverMapEqual i
  rw [Functor.map_comp, Functor.map_comp]
  exact ker.w

#print axioms descendKernelTail
end Q484.HeightFull
