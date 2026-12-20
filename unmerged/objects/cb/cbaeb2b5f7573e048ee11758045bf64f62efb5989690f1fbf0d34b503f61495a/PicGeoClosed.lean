import Q484.HeightFull.PicGeoApply
import Q484.HeightFull.GoodLineZero
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Height
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
variable {S : Scheme.{0}} {L : Over S} {zero : S ⟶ L.left}

theorem picGeoClosedNat {U : S.Opens}
    (N : PicGeoNat (𝔸(Unit; U.toScheme) ↘ U.toScheme) (pullback.snd L.hom U.ι))
    (origin : (N.ev (𝟙 U.toScheme) ⟨homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0),
      by rw [homOfVector_over]⟩).val ≫ pullback.fst L.hom U.ι = U.ι ≫ zero) :
    GoodLineChart L zero U := by
  obtain ⟨t,ho,he⟩ := picGeoIso N
  let h := (isPullback_morphismRestrict L.hom U).flip
  refine ⟨t ≪≫ h.isoPullback.symm, ?_, ?_⟩
  · change (t.hom ≫ h.isoPullback.inv) ≫ (L.hom ∣_ U) = (𝔸(Unit; U.toScheme) ↘ U.toScheme)
    rw [Category.assoc, h.isoPullback_inv_snd, ho]
  · change homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫
      (t.hom ≫ h.isoPullback.inv) ≫ (L.hom ⁻¹ᵁ U).ι = U.ι ≫ zero
    rw [Category.assoc t.hom, h.isoPullback_inv_fst, ← Category.assoc,
      he (f:=𝟙 U.toScheme) ⟨homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0),
        by rw [homOfVector_over]⟩]
    exact origin

theorem picGeoClosedChart {U : S.Opens} {P Q : PicGeoLine U.toScheme}
    (R : PicGeoHom (pullback.snd L.hom U.ι) P Q)
    (origin : (R.rep (𝟙 U.toScheme) 0).val ≫ pullback.fst L.hom U.ι = U.ι ≫ zero) :
    GoodLineChart L zero U := by
  apply picGeoClosedNat (L:=L) (zero:=zero) (U:=U) (picGeoNatHom R)
  change (R.rep (𝟙 U.toScheme) (picGeoScale (P.b _) (Q.b _) (picGeoAffine (𝟙 U.toScheme) ⟨homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0), by rw [homOfVector_over]⟩))).val ≫ pullback.fst L.hom U.ι = U.ι ≫ zero
  rw [picGeoAffine_vector,picGeoScale_zero]
  exact origin

theorem picGeoClosed
    (cover : ∀ y : S, ∃ U : S.Opens, y ∈ U ∧
      ∃ P Q : PicGeoLine U.toScheme, ∃ R : PicGeoHom (pullback.snd L.hom U.ι) P Q,
      (R.rep (𝟙 U.toScheme) 0).val ≫ pullback.fst L.hom U.ι = U.ι ≫ zero) :
    zero ≫ L.hom = 𝟙 S ∧ IsSeparated L.hom ∧ LocallyOfFiniteType L.hom ∧
      IsClosedImmersion zero := by
  have charts : ∀ y : S, ∃ U : S.Opens, y ∈ U ∧ GoodLineChart L zero U := by
    intro y
    obtain ⟨U,hy,P,Q,R,hr⟩ := cover y
    exact ⟨U,hy,picGeoClosedChart R hr⟩
  exact ⟨goodLine_zero_section charts,(goodLineProperties charts).1,
    (goodLineProperties charts).2,goodLine_zero_closed charts⟩
#print axioms picGeoClosed
end Q484.HeightFull


