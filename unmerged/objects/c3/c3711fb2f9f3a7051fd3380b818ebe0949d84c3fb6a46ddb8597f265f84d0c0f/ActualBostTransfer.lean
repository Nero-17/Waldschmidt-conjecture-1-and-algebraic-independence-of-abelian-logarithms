import Q484.HeightFull.PicMilneUniversal

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Main
open Q484.Projection.ProjectiveChart Q484.Local Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {A B : AbelianVariety K}

private noncomputable def bostChangeBase (E : VectorExtension A)
    (e : A.variety ≅ B.variety) [IsMonHom e.hom] : VectorExtension B where
  total := E.total
  projection := E.projection ≫ e.hom
  smooth := by
    change Smooth (E.projection.left ≫ e.hom.left)
    infer_instance
  onto := by
    change Surjective (E.projection.left ≫ e.hom.left)
    infer_instance
  degree := E.degree
  kernel := E.kernel
  natural := E.natural
  faithful := E.faithful
  additive := by
    intro T x y
    rw [← Category.assoc, E.additive]
    have h := MonObj.mul_comp (x.toMul ≫ E.projection) (y.toMul ≫ E.projection) e.hom
    simp only [Category.assoc] at h
    exact h
  exactness := by
    intro T x
    rw [← E.exactness T x]
    change x.toMul ≫ E.projection ≫ e.hom = 1 ↔ x.toMul ≫ E.projection = 1
    rw [← Category.assoc]
    constructor
    · intro h
      apply (cancel_mono e.hom).mp
      rw [h, MonObj.one_comp]
    · intro h
      rw [h, MonObj.one_comp]

theorem actualBostTransfer (E : VectorExtension A) (hu : E.universal)
    (hd : E.degree = 1) (e : A.variety ≅ B.variety)
    [IsMonHom e.hom] [IsMonHom e.inv] :
    ∃ F : VectorExtension B, F.universal ∧ F.degree = 1 := by
  refine ⟨bostChangeBase E e, ?_, hd⟩
  intro F
  letI : IsMonHom e.symm.hom := ‹IsMonHom e.inv›
  obtain ⟨f,⟨hf,ha⟩,unique⟩ := hu (bostChangeBase F e.symm)
  change f ≫ F.projection ≫ e.inv = E.projection at hf
  refine ⟨f, ⟨?_,ha⟩, ?_⟩
  · change f ≫ F.projection = E.projection ≫ e.hom
    rw [← hf, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rintro g ⟨hg,ga⟩
  change g ≫ F.projection = E.projection ≫ e.hom at hg
  refine unique g ⟨?_,ga⟩
  change g ≫ F.projection ≫ e.inv = E.projection
  rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]

attribute [local instance] ActionJinModel.group ActionJinModel.comm

theorem actualBostTransferCurve [NumberField K] (g₂ g₃ : K)
    [(markedShort g₂ g₃).IsElliptic]
    (short : ∀ [GrpObj (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)]
      [IsCommMonObj (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)]
      [Smooth (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆).hom]
      [GeometricallyConnected (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆).hom],
      ∃ E : VectorExtension (vectorCubicAbelianClassical (markedShort g₂ g₃).a₄
        (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)), E.universal ∧ E.degree = 1) :
    PicBostCurve g₂ g₃ := by
  intro jin B e he hi
  obtain ⟨g,c,s,h,i,ih,ii,_⟩ := actionCubicJin jin
  obtain ⟨E,hu,hd⟩ := @short g c s h
  letI : IsMonHom (i.symm ≪≫ e).hom := show IsMonHom (i.inv ≫ e.hom) by infer_instance
  letI : IsMonHom (i.symm ≪≫ e).inv := show IsMonHom (e.inv ≫ i.hom) by infer_instance
  exact actualBostTransfer E hu hd (i.symm ≪≫ e)

#print axioms actualBostTransfer
#print axioms actualBostTransferCurve
end Q484.HeightFull

