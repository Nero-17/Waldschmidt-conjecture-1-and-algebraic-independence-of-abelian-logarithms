import Q484.HeightFull.DescendFiberPair
import Q484.HeightFull.ActionRankProperPower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem descendPairFinite {R : Type} [CommRing R] [IsNoetherianRing R]
    (J : Type) [Finite J] (Z : Over (Spec (.of R))) [IsProper Z.hom]
    (A : Z.left.Opens) :
    let u := A.ι ≫ Z.hom
    let v := (schemeTorus R J).hom
    CompactSpace (pullback u v : Scheme.{0}) ∧ QuasiSeparatedSpace (pullback u v : Scheme.{0}) ∧
      LocallyOfFinitePresentation (pullback.fst u v ≫ u) := by
  intro u v
  have := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : AlgebraicGeometry.IsNoetherian Z.left := ⟨⟩
  have : CompactSpace A.toScheme := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (A : Set Z.left))
  have hv : LocallyOfFiniteType v := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))))
    apply HasRingHomProperty.Spec_iff.mpr
    change (algebraMap R (torusRing R J)).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hc : QuasiCompact v := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))))
    infer_instance
  have hu : LocallyOfFiniteType u := by unfold u; infer_instance
  have hft : LocallyOfFiniteType (pullback.fst u v ≫ u) := by infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst u v ≫ u)
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (pullback.fst u v),inferInstance,
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hft⟩

#print axioms descendPairFinite
end Q484.HeightFull
