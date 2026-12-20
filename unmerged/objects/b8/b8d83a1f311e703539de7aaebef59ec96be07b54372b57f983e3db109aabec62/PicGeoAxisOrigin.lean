import Q484.HeightFull.PicGeoAxisLinear
import Q484.HeightFull.PicGeoChartAvoid
import Q484.HeightFull.PicIdealComplement

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem picGeoAxisOrigin {K : Type} [Field K] (C : AbelianVariety K)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    [GrpObj (picIdealTotal C L zero)] [IsMonHom (picIdealProj C L zero)]
    (sec : zero ≫ L.hom = 𝟙 _) (U : C.variety.left.Opens)
    (b : Spec (.of K) ⟶ U.toScheme)
    (hb : b ≫ U.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left)
    (j : 𝔸(Unit; U.toScheme) ⟶ L.left)
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) j U.ι L.hom)
    (hz : U.ι ≫ zero = homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ j) :
    ∃ d : Γ(Spec (.of K), ⊤)ˣ, ∀ X : Over (Spec (.of K)),
      (1 : X ⟶ picIdealTotal C L zero).left ≫ (picIdealInc C L zero).left =
        homOfVector (X.hom ≫ b) (fun _ : Unit => X.hom.appTop d.val) ≫ j := by
  obtain ⟨linear,nat,coord⟩ := picGeoAxisLinear C L U b hb j H 1
  simp only [Units.val_one,map_one,mul_one] at coord
  let B := Over.mk (𝟙 (Spec (.of K)))
  have hoverBase : ((1 : B ⟶ picIdealTotal C L zero).left ≫ (picIdealInc C L zero).left) ≫
      L.hom = (1 : B ⟶ C.variety).left := by
    rw [Category.assoc]
    change ((1 : B ⟶ picIdealTotal C L zero) ≫ picIdealProj C L zero).left = _
    rw [MonObj.one_comp]
  obtain ⟨a,ha⟩ := (linear B).surjective ⟨_,hoverBase⟩
  have he : (linear B a).val =
      (1 : B ⟶ picIdealTotal C L zero).left ≫ (picIdealInc C L zero).left :=
    congrArg Subtype.val ha
  have hu : IsUnit a := by
    apply (picGeoChartAvoid L zero sec U j H hz (B.hom ≫ b) a).mpr
    rw [← coord B a,he,← picIdealComplement C L zero]
    rintro _ ⟨x,rfl⟩
    exact ⟨(1 : B ⟶ picIdealTotal C L zero).left x,rfl⟩
  refine ⟨hu.unit,?_⟩
  intro X
  let g : X ⟶ B := Over.homMk X.hom (Category.comp_id _)
  change _ = homOfVector (X.hom ≫ b) (fun _ : Unit => g.left.appTop a) ≫ j
  rw [← coord X (g.left.appTop a),nat B X g a,he,← Category.assoc]
  change _ = (g ≫ (1 : B ⟶ picIdealTotal C L zero)).left ≫ (picIdealInc C L zero).left
  rw [MonObj.comp_one]

#print axioms picGeoAxisOrigin
end Q484.HeightFull
