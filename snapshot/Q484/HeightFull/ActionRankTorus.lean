import Q484.HeightFull.ActionRankMilneGeneric
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K J : Type} [Field K]

private theorem comparisonIso {D : Type*} [Category D] {P X Y Z : D}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g]
    (h : IsPullback a b f g) : IsIso (pullback.lift a b h.w) := by
  have he : pullback.lift a b h.w = h.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, h.isoPullback_hom_fst]
    · rw [pullback.lift_snd, h.isoPullback_hom_snd]
  rw [he]
  infer_instance

theorem actionRankTorusIso {G B : Over (Spec (.of K))} [GrpObj B]
    {c : schemeTorus K J ⟶ G} {arrow : G ⟶ B}
    (ker : IsPullback c (lineBase _) arrow 1) :
    IsIso (pullback.lift c (lineBase _) ker.w) ∧
    IsIso (pullback.lift c.left (lineBase _).left (ker.map (Over.forget _)).w) :=
  ⟨comparisonIso ker, comparisonIso (ker.map (Over.forget _))⟩

theorem actionRankTorus (K J : Type) [Field K] [Finite J] :
    QuasiCompact (schemeTorus K J).hom ∧ LocallyOfFinitePresentation (schemeTorus K J).hom ∧
    QuasiSeparated (schemeTorus K J).hom := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap K (torusRing K J)))) ∧
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap K (torusRing K J)))) ∧
    QuasiSeparated (Spec.map (CommRingCat.ofHom (algebraMap K (torusRing K J))))
  refine ⟨inferInstance, LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ?_, inferInstance⟩
  apply HasRingHomProperty.Spec_iff.mpr
  change (algebraMap K (torusRing K J)).FiniteType
  exact RingHom.finiteType_algebraMap.mpr inferInstance

#print axioms actionRankTorusIso
#print axioms actionRankTorus
end Q484.HeightFull
