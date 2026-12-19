import Q484.HeightFull.PicGeoGlueCompose
import Q484.HeightFull.PicGeoGlueNat

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {S T : Scheme.{0}}

theorem picTotalLiftLaw (U V W : S.Opens)
    (u : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ)
    (v : Γ((U ⊓ W : S.Opens).toScheme, ⊤)ˣ)
    (w : Γ((V ⊓ W : S.Opens).toScheme, ⊤)ˣ)
    (h : let D := (U ⊓ V) ⊓ W
         let ij : D ≤ U ⊓ V := inf_le_left
         let jk : D ≤ V ⊓ W := le_inf (ij.trans inf_le_right) inf_le_right
         let ik : D ≤ U ⊓ W := le_inf (ij.trans inf_le_left) inf_le_right
         picGeoGlueUnit (S.homOfLE ij) u * picGeoGlueUnit (S.homOfLE jk) w =
           picGeoGlueUnit (S.homOfLE ik) v) :
    PicGeoUnitTriple U V W u v w := by
  intro D x y z ex ez
  let R := (U ⊓ V) ⊓ W
  have hr : Set.range (x ≫ (U ⊓ V : S.Opens).ι) ⊆ Set.range R.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨a,rfl⟩
    constructor
    · exact (x a).property
    · rw [ex]
      exact (y a).property.2
  let t := IsOpenImmersion.lift R.ι (x ≫ (U ⊓ V : S.Opens).ι) hr
  have ht : t ≫ R.ι = x ≫ (U ⊓ V : S.Opens).ι := IsOpenImmersion.lift_fac _ _ _
  have eq (B : S.Opens) (j : R ≤ B) (b : D ⟶ B.toScheme)
      (hb : b ≫ B.ι = x ≫ (U ⊓ V : S.Opens).ι) : t ≫ S.homOfLE j = b := by
    rw [← cancel_mono B.ι, Category.assoc, Scheme.homOfLE_ι, ht, hb]
  let ij : R ≤ U ⊓ V := inf_le_left
  let jk : R ≤ V ⊓ W := le_inf (ij.trans inf_le_right) inf_le_right
  let ik : R ≤ U ⊓ W := le_inf (ij.trans inf_le_left) inf_le_right
  have e := congrArg (picGeoGlueUnit t) h
  change picGeoGlueUnit t (picGeoGlueUnit (S.homOfLE ij) u *
    picGeoGlueUnit (S.homOfLE jk) w) = picGeoGlueUnit t (picGeoGlueUnit (S.homOfLE ik) v) at e
  rw [map_mul] at e
  have f := congrArg Units.val e
  change t.appTop (↑(picGeoGlueUnit (S.homOfLE ij) u)) *
    t.appTop (↑(picGeoGlueUnit (S.homOfLE jk) w)) =
    t.appTop (↑(picGeoGlueUnit (S.homOfLE ik) v)) at f
  rw [← picGeoGlueUnit_comp, ← picGeoGlueUnit_comp, ← picGeoGlueUnit_comp,
    eq _ ij x rfl, eq _ jk z ez, eq _ ik y ex.symm, mul_comm] at f
  exact f

#print axioms picTotalLiftLaw
end
end Q484.HeightFull
