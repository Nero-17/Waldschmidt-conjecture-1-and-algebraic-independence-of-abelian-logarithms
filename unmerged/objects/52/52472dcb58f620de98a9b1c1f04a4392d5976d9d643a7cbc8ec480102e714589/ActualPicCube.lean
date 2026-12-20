import Q484.HeightFull.PicIdealCube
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


private theorem actualPicCubeClear {G : Type*} [CommGroup G] (k l a b c d e f : G)
    (h : l * (a / c) * (b / d) = e / f * k) :
    l * f * a * b = k * e * d * c := by
  rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc, div_mul_eq_mul_div,
    div_eq_iff_eq_mul, div_mul_eq_mul_div] at h
  have H := (div_eq_iff_eq_mul.mp h.symm).symm
  calc
    _ = l * (a * b) * f := by ac_rfl
    _ = e * k * (c * d) := H
    _ = _ := by ac_rfl

/-- The multiplication law on all test schemes gives the cleared cube identity.
Only units of global sections enter, even on nonreduced tests. -/
theorem actualPicCubeOfK (mulLaw :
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
      picGeoGlueUnit s (picTotalRatio r h.index h'.index) * k f g h a) : PicIdealCube65 x r := by
  obtain ⟨k,knat,shift⟩ := mulLaw
  refine ⟨k,knat,?_⟩
  intro T f g h f' g' h' a a' p q s hp hf hq hg hs hh
  have law := shift f g h f' g' h' a a' p q s hp hf hq hg hs hh
  simp only [picTotalRatio,map_div] at law
  exact actualPicCubeClear (k f g h a) (k f' g' h' a')
    (picIdealCubeSource x r f.index f'.index p) (picIdealCubeSource x r g.index g'.index q)
    (picIdealCubeTarget x r f.index f'.index p) (picIdealCubeTarget x r g.index g'.index q)
    (picIdealCubeSource x r h.index h'.index s) (picIdealCubeTarget x r h.index h'.index s)
    law

#print axioms actualPicCubeOfK
end
end Q484.HeightFull
