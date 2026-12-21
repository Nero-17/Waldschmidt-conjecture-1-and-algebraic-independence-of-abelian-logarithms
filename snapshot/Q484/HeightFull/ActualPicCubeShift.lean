import Q484.HeightFull.ActualPicCube
import Q484.HeightFull.PicTotalFrameChange

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

theorem actualPicCubeDelta {S T : Scheme.{0}} {B : Over S} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens}
    (w : ∀ i j, Γ((U i ⊓ U j : B.left.Opens).toScheme, ⊤)ˣ)
    (f g : PicFrame (B := B) U T) (a : f.base = g.base)
    (p : T ⟶ (U f.index ⊓ U g.index : B.left.Opens).toScheme)
    (hp : p ≫ (U f.index ⊓ U g.index : B.left.Opens).ι = f.base) :
    picGeoGlueUnit p (w f.index g.index) = picFrameDelta w f g a := by
  have eq : p = (PicFrame.common f g a).choose :=
    (cancel_mono (U f.index ⊓ U g.index : B.left.Opens).ι).mp
      (hp.trans (PicFrame.common f g a).choose_spec.symm)
  rw [eq]
  rfl

theorem actualPicCubeOfShift {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    {e : C.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e] {b : K}
    (x : C.points)
    (r : ∀ i j : PicGeoIdeal e b, Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤)ˣ)
    (k : ∀ {T : Scheme.{0}} (f g h : PicFrame (B := C.variety)
      (fun i : PicGeoPair e b x => i.W) T), f.good g h → Γ(T, ⊤)ˣ)
    (knat : ∀ {T V : Scheme.{0}} (u : V ⟶ T) (f g h : PicFrame (B := C.variety)
      (fun i : PicGeoPair e b x => i.W) T) (a : f.good g h),
      k (f.pre u) (g.pre u) (h.pre u) (PicFrame.pull u a) = picGeoGlueUnit u (k f g h a))
    (shift : ∀ {T : Scheme.{0}} (f g h F G H : PicFrame (B := C.variety)
      (fun i : PicGeoPair e b x => i.W) T) (a : f.good g h) (d : F.good G H)
      (hf : f.base = F.base) (hg : g.base = G.base) (hh : h.base = H.base),
      k F G H d * picFrameDelta (picTotalRatio r) f F hf *
        picFrameDelta (picTotalRatio r) g G hg =
        picFrameDelta (picTotalRatio r) h H hh * k f g h a) :
    PicIdealCube65 x r := by
  refine actualPicCubeOfK x r ⟨k,knat,?_⟩
  intro T f g h F G H a d p q s hp hf hq hg hs hh
  rw [actualPicCubeDelta (picTotalRatio r) f F hf p hp,
      actualPicCubeDelta (picTotalRatio r) g G hg q hq,
      actualPicCubeDelta (picTotalRatio r) h H hh s hs]
  exact shift f g h F G H a d hf hg hh

#print axioms actualPicCubeOfShift
end Q484.HeightFull
