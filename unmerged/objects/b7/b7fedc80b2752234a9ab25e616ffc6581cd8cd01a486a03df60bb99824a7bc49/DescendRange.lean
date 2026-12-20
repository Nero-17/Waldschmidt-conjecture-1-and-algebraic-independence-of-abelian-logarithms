import Q484.HeightFull.ActionSubSplit

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry ProductBase
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem descendComparison {S T U V : Scheme.{0}} {b : U ⟶ S}
    {t : T ⟶ S} (p : U ⟶ T) (x : V ⟶ S) (h : p ≫ t = b) :
    ∃ e : pullback b x ≅ pullback p (pullback.fst t x),
      e.hom ≫ pullback.snd _ _ = pullback.lift (pullback.fst b x ≫ p) (pullback.snd b x)
        (by rw [Category.assoc,h,pullback.condition]) := by
  subst b
  refine ⟨(pullbackRightPullbackFstIso t x p).symm, ?_⟩
  apply pullback.hom_ext <;> simp

variable {L : Type} [Field L] [NumberField L] (K : Type) [Field K] [Algebra L K]
  {B : AbelianVariety L} {Y : Over (Spec (.of L))} (i : Y ⟶ B.variety)

noncomputable def descendBaseMap :
    pullback Y.hom (fieldSpecMap L K) ⟶ pullback B.variety.hom (fieldSpecMap L K) :=
  pullback.lift (pullback.fst _ _ ≫ i.left) (pullback.snd _ _)
    (by rw [Category.assoc,Over.w,pullback.condition])

theorem descendBaseMap_fst :
    descendBaseMap K i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ i.left :=
  pullback.lift_fst _ _ _

theorem descendBaseMap_snd :
    descendBaseMap K i ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

instance [IsClosedImmersion i.left] : IsClosedImmersion (descendBaseMap K i) := by
  obtain ⟨e,he⟩ := descendComparison i.left (fieldSpecMap L K) (Over.w i)
  unfold descendBaseMap
  rw [← he]
  infer_instance

theorem descendBaseMap_range :
    Set.range (descendBaseMap K i) =
      (pullback.fst B.variety.hom (fieldSpecMap L K)) ⁻¹' Set.range i.left := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨pullback.fst Y.hom (fieldSpecMap L K) z,congrArg (fun f => f z) (descendBaseMap_fst K i).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨e,he⟩ := descendComparison i.left (fieldSpecMap L K) (Over.w i)
    obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := i.left) (g := pullback.fst B.variety.hom (fieldSpecMap L K)) y x hy
    refine ⟨e.inv z,?_⟩
    change (e.inv ≫ descendBaseMap K i) z = x
    unfold descendBaseMap
    rw [← he,Iso.inv_hom_id_assoc]
    exact hz

#print axioms descendBaseMap_range
end Q484.HeightFull

