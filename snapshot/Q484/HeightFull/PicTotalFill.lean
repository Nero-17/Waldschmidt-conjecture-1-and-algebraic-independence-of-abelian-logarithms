import Q484.HeightFull.PicGeoChartUnit
import Q484.HeightFull.PicTotalTranslations
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (C : AbelianVariety K) (L : Over C.variety.left)
    (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero] (sec : zero ≫ L.hom = 𝟙 _)
    {I : Type*} (U : I → C.variety.left.Opens)
    (j : ∀ i, 𝔸(Unit; (U i).toScheme) ⟶ L.left)
    (H : ∀ i, IsPullback (𝔸(Unit; (U i).toScheme) ↘ (U i).toScheme) (j i) (U i).ι L.hom)
    (hz : ∀ i, (U i).ι ≫ zero =
      homOfVector (𝟙 (U i).toScheme) (fun _ : Unit => 0) ≫ j i)

theorem picTotalFill (cover : ∀ q : C.variety.left, ∃ i, q ∈ U i)
    (R : PicTri (picIdealTotal C L zero).left) {X : Scheme.{0}} (x y z : X ⟶ C.variety.left)
    (law : ∀ (V : X.Opens) (i l m : I) (f : V.toScheme ⟶ (U i).toScheme)
      (g : V.toScheme ⟶ (U l).toScheme) (h : V.toScheme ⟶ (U m).toScheme),
      f ≫ (U i).ι = V.ι ≫ x → g ≫ (U l).ι = V.ι ≫ y → h ≫ (U m).ι = V.ι ≫ z →
      ∃ κ : Γ(V.toScheme, ⊤)ˣ, ∀ a b : Γ(V.toScheme, ⊤)ˣ,
        R _ (picGeoChartUnit C L zero sec (U i) (j i) (H i) (hz i) f a).val (picGeoChartUnit C L zero sec (U l) (j l) (H l) (hz l) g b).val (picGeoChartUnit C L zero sec (U m) (j m) (H m) (hz m) h (κ * a * b)).val)
    (t : X) :
    ∃ V : X.Opens, t ∈ V ∧
      (∀ r s : V.toScheme ⟶ (picIdealTotal C L zero).left, r ≫ (picIdealProj C L zero).left = V.ι ≫ x → s ≫ (picIdealProj C L zero).left = V.ι ≫ y →
        ∃ w : V.toScheme ⟶ (picIdealTotal C L zero).left, w ≫ (picIdealProj C L zero).left = V.ι ≫ z ∧ R _ r s w) ∧
      (∀ r w : V.toScheme ⟶ (picIdealTotal C L zero).left, r ≫ (picIdealProj C L zero).left = V.ι ≫ x → w ≫ (picIdealProj C L zero).left = V.ι ≫ z →
        ∃ s : V.toScheme ⟶ (picIdealTotal C L zero).left, s ≫ (picIdealProj C L zero).left = V.ι ≫ y ∧ R _ r s w) := by
  obtain ⟨i,hi⟩ := cover (x t)
  obtain ⟨l,hl⟩ := cover (y t)
  obtain ⟨m,hm⟩ := cover (z t)
  let V := (x ⁻¹ᵁ U i) ⊓ (y ⁻¹ᵁ U l) ⊓ (z ⁻¹ᵁ U m)
  have ax : V ≤ x ⁻¹ᵁ U i := inf_le_left.trans inf_le_left
  have ay : V ≤ y ⁻¹ᵁ U l := inf_le_left.trans inf_le_right
  have az : V ≤ z ⁻¹ᵁ U m := inf_le_right
  let f := x.resLE (U i) V ax
  let g := y.resLE (U l) V ay
  let h := z.resLE (U m) V az
  have hf : f ≫ (U i).ι = V.ι ≫ x := Scheme.Hom.resLE_comp_ι x ax
  have hg : g ≫ (U l).ι = V.ι ≫ y := Scheme.Hom.resLE_comp_ι y ay
  have hh : h ≫ (U m).ι = V.ι ≫ z := Scheme.Hom.resLE_comp_ι z az
  obtain ⟨κ,mul⟩ := law V i l m f g h hf hg hh
  let F := picGeoChartUnit C L zero sec (U i) (j i) (H i) (hz i) f
  let B := picGeoChartUnit C L zero sec (U l) (j l) (H l) (hz l) g
  let D := picGeoChartUnit C L zero sec (U m) (j m) (H m) (hz m) h
  refine ⟨V,⟨⟨hi,hl⟩,hm⟩,?_,?_⟩
  · intro r s hr hs
    obtain ⟨a,ha⟩ := F.surjective ⟨r,hr.trans hf.symm⟩
    obtain ⟨b,hb⟩ := B.surjective ⟨s,hs.trans hg.symm⟩
    refine ⟨(D (κ * a * b)).val,(D (κ * a * b)).property.trans hh,?_⟩
    have e := mul a b
    change R _ (F a).val (B b).val (D (κ * a * b)).val at e
    rw [ha,hb] at e
    exact e
  · intro r w hr hw
    obtain ⟨a,ha⟩ := F.surjective ⟨r,hr.trans hf.symm⟩
    obtain ⟨c,hc⟩ := D.surjective ⟨w,hw.trans hh.symm⟩
    let b := (κ * a)⁻¹ * c
    refine ⟨(B b).val,(B b).property.trans hg,?_⟩
    have e := mul a b
    change R _ (F a).val (B b).val (D (κ * a * b)).val at e
    have eq : κ * a * b = c := mul_inv_cancel_left _ _
    rw [ha,eq,hc] at e
    exact e

#print axioms picTotalFill
end Q484.HeightFull
