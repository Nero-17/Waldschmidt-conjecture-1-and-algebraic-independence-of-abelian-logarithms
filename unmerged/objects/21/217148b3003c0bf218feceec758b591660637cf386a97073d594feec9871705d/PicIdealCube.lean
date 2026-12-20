import Q484.HeightFull.PicTotalRatio
import Q484.HeightFull.PicTotalFrame
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 280000
set_option maxRecDepth 10000
noncomputable section
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
variable {e : C.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e] {b : K}
variable (x : C.points)
    (r : ∀ i j : PicGeoIdeal e b, Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤)ˣ)


def picIdealCubeSource {T : Scheme.{0}} (i j : PicGeoPair e b x)
    (p : T ⟶ (i.W ⊓ j.W : C.variety.left.Opens).toScheme) : Γ(T, ⊤)ˣ :=
  picGeoGlueUnit p (picGeoGlueUnit (C.variety.left.homOfLE (inf_le_inf i.h j.h))
    (r (picTotalSrc i) (picTotalSrc j)))

def picIdealCubeTarget {T : Scheme.{0}} (i j : PicGeoPair e b x)
    (p : T ⟶ (i.W ⊓ j.W : C.variety.left.Opens).toScheme) : Γ(T, ⊤)ˣ :=
  picGeoGlueUnit p (picGeoGlueUnit (picTotalShift i j)
    (r (picTotalTgt i) (picTotalTgt j)))

/-- Milne 1986, p.111, Corollary 6.5 in local coordinates, on C × C
with the two projections and the constant x. The same basis of the constant
seventh factor I(x) is used in every chart. -/
def PicIdealCube65 : Prop :=
  ∃ k : ∀ {T : Scheme.{0}} (f g h : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) T), f.good g h → Γ(T, ⊤)ˣ,
    (∀ {T V : Scheme.{0}} (u : V ⟶ T) (f g h : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) T) (a : f.good g h),
      k (f.pre u) (g.pre u) (h.pre u) (PicFrame.pull u a) = picGeoGlueUnit u (k f g h a)) ∧
    ∀ {T : Scheme.{0}} (f g h f' g' h' : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) T) (a : f.good g h) (a' : f'.good g' h')
      (p : T ⟶ (f.index.W ⊓ f'.index.W : C.variety.left.Opens).toScheme)
      (q : T ⟶ (g.index.W ⊓ g'.index.W : C.variety.left.Opens).toScheme)
      (s : T ⟶ (h.index.W ⊓ h'.index.W : C.variety.left.Opens).toScheme),
      p ≫ (f.index.W ⊓ f'.index.W : C.variety.left.Opens).ι = f.base →
      f.base = f'.base →
      q ≫ (g.index.W ⊓ g'.index.W : C.variety.left.Opens).ι = g.base →
      g.base = g'.base →
      s ≫ (h.index.W ⊓ h'.index.W : C.variety.left.Opens).ι = h.base →
      h.base = h'.base →
      k f' g' h' a' * picIdealCubeTarget x r h.index h'.index s *
        picIdealCubeSource x r f.index f'.index p * picIdealCubeSource x r g.index g'.index q =
      k f g h a * picIdealCubeSource x r h.index h'.index s *
        picIdealCubeTarget x r g.index g'.index q * picIdealCubeTarget x r f.index f'.index p

private theorem picIdealCubeCancel {G : Type*} [CommGroup G] (k l a b c d e f : G)
    (h : l * f * a * b = k * e * d * c) :
    l * (a / c) * (b / d) = e / f * k := by
  rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc, div_mul_eq_mul_div,
    div_eq_iff_eq_mul, div_mul_eq_mul_div]
  symm
  rw [div_eq_iff_eq_mul]
  symm
  calc
    _ = l * f * a * b := by ac_rfl
    _ = k * e * d * c := h
    _ = _ := by ac_rfl

theorem picIdealCubeK (cube : PicIdealCube65 x r) :
  ∃ k : ∀ {T : Scheme.{0}} (f g h : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) T), f.good g h → Γ(T, ⊤)ˣ,
    (∀ {T V : Scheme.{0}} (u : V ⟶ T) (f g h : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) T) (a : f.good g h),
      k (f.pre u) (g.pre u) (h.pre u) (PicFrame.pull u a) = picGeoGlueUnit u (k f g h a)) ∧
    ∀ {T : Scheme.{0}} (f g h f' g' h' : PicFrame (B := C.variety) (fun i : PicGeoPair e b x => i.W) T) (a : f.good g h) (a' : f'.good g' h')
      (p : T ⟶ (f.index.W ⊓ f'.index.W : C.variety.left.Opens).toScheme)
      (q : T ⟶ (g.index.W ⊓ g'.index.W : C.variety.left.Opens).toScheme)
      (s : T ⟶ (h.index.W ⊓ h'.index.W : C.variety.left.Opens).toScheme),
      p ≫ (f.index.W ⊓ f'.index.W : C.variety.left.Opens).ι = f.base →
      f.base = f'.base →
      q ≫ (g.index.W ⊓ g'.index.W : C.variety.left.Opens).ι = g.base →
      g.base = g'.base →
      s ≫ (h.index.W ⊓ h'.index.W : C.variety.left.Opens).ι = h.base →
      h.base = h'.base →
      k f' g' h' a' * picGeoGlueUnit p (picTotalRatio r f.index f'.index) *
        picGeoGlueUnit q (picTotalRatio r g.index g'.index) =
      picGeoGlueUnit s (picTotalRatio r h.index h'.index) * k f g h a := by
  obtain ⟨k,nat,law⟩ := cube
  refine ⟨k,nat,?_⟩
  intro T f g h f' g' h' a a' p q s hp hf hq hg hs hh
  simp only [picTotalRatio,map_div]
  exact picIdealCubeCancel (k f g h a) (k f' g' h' a')
    (picIdealCubeSource x r f.index f'.index p) (picIdealCubeSource x r g.index g'.index q)
    (picIdealCubeTarget x r f.index f'.index p) (picIdealCubeTarget x r g.index g'.index q)
    (picIdealCubeSource x r h.index h'.index s) (picIdealCubeTarget x r h.index h'.index s)
    (law f g h f' g' h' a a' p q s hp hf hq hg hs hh)

#print axioms picIdealCubeK
end
end Q484.HeightFull

