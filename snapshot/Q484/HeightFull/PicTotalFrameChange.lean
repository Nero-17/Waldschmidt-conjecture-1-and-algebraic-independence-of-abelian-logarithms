import Q484.HeightFull.PicTotalFrame
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {S T V : Scheme.{0}} {B : Over S} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens}

noncomputable def picFrameDelta (w : ∀ i j, Γ((U i ⊓ U j : B.left.Opens).toScheme, ⊤)ˣ)
    (f g : PicFrame (B := B) U T) (e : f.base = g.base) : Γ(T, ⊤)ˣ :=
  picGeoGlueUnit (PicFrame.common f g e).choose (w f.index g.index)

variable {K : Type} [Field K] (C : AbelianVariety K) (L : Over C.variety.left)
    (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero] (sec : zero ≫ L.hom = 𝟙 _)
    {J : Type*} (W : J → C.variety.left.Opens)
    (j : ∀ i, 𝔸(Unit; (W i).toScheme) ⟶ L.left)
    (H : ∀ i, IsPullback (𝔸(Unit; (W i).toScheme) ↘ (W i).toScheme) (j i) (W i).ι L.hom)
    (hz : ∀ i, (W i).ι ≫ zero =
      homOfVector (𝟙 (W i).toScheme) (fun _ : Unit => 0) ≫ j i)


theorem picTotalFrameChange (w : ∀ i l, Γ((W i ⊓ W l : C.variety.left.Opens).toScheme, ⊤)ˣ)
    (glue : ∀ i l, picGeoGlueSwap (W i) (W l) (w i l) ≫ picGeoGlueFirst (W l) (W i) ≫ j l =
      picGeoGlueFirst (W i) (W l) ≫ j i)
    (f g : PicFrame (B := C.variety) W T) (e : f.base = g.base) (a : Γ(T, ⊤)ˣ) :
    (picGeoChartUnit C L zero sec (W f.index) (j f.index) (H f.index) (hz f.index) f.lift a).val =
    (picGeoChartUnit C L zero sec (W g.index) (j g.index) (H g.index) (hz g.index)
      g.lift (picFrameDelta w f g e * a)).val := by
  have h := (PicFrame.common f g e).choose_spec
  exact picGeoChartUnitChange C L zero sec _ _ _ _ _ _ _ _ _ (glue f.index g.index)
    (PicFrame.common f g e).choose f.lift g.lift h (h.trans e) a

#print axioms picTotalFrameChange
end Q484.HeightFull
