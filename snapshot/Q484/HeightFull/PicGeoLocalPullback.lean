import Q484.HeightFull.PicGeoLocal
import Q484.HeightFull.PicGeoGlueNat
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
noncomputable section
variable {S X U Y : Scheme.{0}} {π : Y ⟶ U} {j : Y ⟶ X} {i : U ⟶ S} {p : X ⟶ S}

def picGeoLiftEquiv (H : IsPullback π j i p) {D : Scheme} (f : D ⟶ U) :
    PicGeoPt p (f ≫ i) ≃ PicGeoPt π f where
  toFun g := ⟨H.lift f g.val g.property.symm,H.lift_fst _ _ _⟩
  invFun a := ⟨a.val ≫ j,by rw [Category.assoc,← H.w,← Category.assoc,a.property]⟩
  left_inv g := Subtype.ext (H.lift_snd _ _ _)
  right_inv a := by
    apply Subtype.ext
    apply H.hom_ext
    · exact (H.lift_fst _ _ _).trans a.property.symm
    · exact H.lift_snd _ _ _

theorem picGeoLiftEquiv_pre (H : IsPullback π j i p) {D D' : Scheme}
    {f : D ⟶ U} (k : D' ⟶ D) (g : PicGeoPt p (f ≫ i)) :
    picGeoLiftEquiv H (k ≫ f) (picGeoRestrictPre p i f k g) =
      picGeoPre k (picGeoLiftEquiv H f g) := by
  apply (picGeoLiftEquiv H (k ≫ f)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  change k ≫ g.val = (k ≫ H.lift f g.val g.property.symm) ≫ j
  rw [Category.assoc,H.lift_snd]

variable {j' : 𝔸(Unit; U) ⟶ X}
def picGeoLocalPullback (H : IsPullback (𝔸(Unit; U) ↘ U) j' i p) :
    PicGeoLocal p i where
  coord f := (picGeoLiftEquiv H f).trans (picGeoAffine f)
  natural := by
    intro D D' f k g
    simp only [Equiv.trans_apply,picGeoLiftEquiv_pre,picGeoGluePre]

theorem picGeoLocalPullback_symm (H : IsPullback (𝔸(Unit; U) ↘ U) j' i p)
    {D : Scheme} (f : D ⟶ U) (z : Γ(D, ⊤)) :
    (((picGeoLocalPullback H).coord f).symm z).val =
      homOfVector f (fun _ : Unit => z) ≫ j' := rfl

theorem picGeoLocalPullback_zero (H : IsPullback (𝔸(Unit; U) ↘ U) j' i p) :
    (((picGeoLocalPullback H).coord (𝟙 U)).symm 0).val =
      homOfVector (𝟙 U) (fun _ : Unit => 0) ≫ j' := rfl

#print axioms picGeoLocalPullback
#print axioms picGeoLocalPullback_zero
end
end Q484.HeightFull
