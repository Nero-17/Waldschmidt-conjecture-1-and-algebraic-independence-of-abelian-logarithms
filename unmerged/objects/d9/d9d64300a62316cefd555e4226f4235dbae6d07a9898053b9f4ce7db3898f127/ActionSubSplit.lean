import Q484.HeightFull.ActionSubReduced

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry ProductBase
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2500000

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
  [IsGalois L K] [IsAlgClosed K] [CharZero K]

noncomputable def actionSubFibreIso (Y : Over (Spec (.of L))) :
    pullback Y.hom (fieldSpecMap L K) ≅ pullback Y.hom (fieldSpecMap L (AlgebraicClosure L)) := by
  letI : IsAlgClosure L K := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv L (AlgebraicClosure L) K
  let i := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  refine asIso (pullback.map _ _ _ _ (𝟙 _) i.hom (𝟙 _) (by simp) ?_)
  rw [Category.comp_id]
  change Spec.map (CommRingCat.ofHom (algebraMap L K)) =
    Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L)))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact (e.commutes x).symm

variable {B : AbelianVariety L} {Y : Over (Spec (.of L))}
  {Z : Scheme} {j : Z ⟶ pullback B.variety.hom (fieldSpecMap L K)}

def actionSubImage (K : Type) [Field K] [Algebra L K] (i : Y ⟶ B.variety) :
    Set (B.pointsOver K) :=
  {x | ∃ f : Over.mk (fieldSpecMap L K) ⟶ Y, f ≫ i = x.toMul}

theorem actionSubImage_eq (i : Y ⟶ B.variety) [IsClosedImmersion j]
    (e : pullback Y.hom (fieldSpecMap L K) ≅ Z)
    (h : e.hom ≫ j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ i.left)
    (hs : e.hom ≫ j ≫ pullback.snd _ _ = pullback.snd _ _) :
    actionSubImage K i = baseSupport B K ⁻¹' Set.range j := by
  ext x
  constructor
  · rintro ⟨f,hf⟩
    let t := pullback.lift f.left (𝟙 (Spec (.of K))) (show f.left ≫ Y.hom = 𝟙 (Spec (.of K)) ≫ fieldSpecMap L K by
      rw [Over.w,Category.id_comp]; rfl)
    have ht : (t ≫ e.hom) ≫ j = baseLift B K x := by
      apply pullback.hom_ext
      · rw [Category.assoc,Category.assoc,h,← Category.assoc,baseLift_fst]
        exact (congrArg (fun z => z ≫ i.left) (pullback.lift_fst _ _ _)).trans
          (congrArg (fun z => Over.Hom.left z) hf)
      · rw [Category.assoc,Category.assoc,hs,baseLift_snd]
        exact pullback.lift_snd _ _ _
    exact ⟨(t ≫ e.hom) (⊥ : PrimeSpectrum K),congrArg (fun g => g (⊥ : PrimeSpectrum K)) ht⟩
  · intro hx
    have hk : j.ker ≤ (baseLift B K x).ker := by
      rw [← map_bot (baseLift B K x), le_map_iff_comap_le, le_bot_iff,
        ← support_eq_top_iff, support_comap, ← top_le_iff]
      intro y _
      apply j.range_subset_ker_support
      rw [Subsingleton.elim y (⊥ : PrimeSpectrum K)]
      exact hx
    let t := IsClosedImmersion.lift j (baseLift B K x) hk ≫ e.inv
    have ht : t ≫ e.hom ≫ j = baseLift B K x := by
      simp only [t, Category.assoc, Iso.inv_hom_id_assoc, IsClosedImmersion.lift_fac]
    have hw : (t ≫ pullback.fst _ _) ≫ Y.hom = fieldSpecMap L K := by
      rw [Category.assoc,pullback.condition,← hs,← Category.assoc e.hom,← Category.assoc t (e.hom ≫ j ≫ pullback.snd _ _)]
      rw [← Category.assoc t (e.hom ≫ j),ht,baseLift_snd,Category.id_comp]
    refine ⟨Over.homMk (t ≫ pullback.fst _ _) hw,?_⟩
    apply Over.OverMorphism.ext
    change (t ≫ pullback.fst _ _) ≫ i.left = x.toMul.left
    rw [Category.assoc,← h,← Category.assoc e.hom,← Category.assoc,ht,baseLift_fst]

end Q484.HeightFull
