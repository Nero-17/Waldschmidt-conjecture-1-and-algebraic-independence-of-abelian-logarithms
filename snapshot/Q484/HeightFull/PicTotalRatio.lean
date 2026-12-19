import Q484.HeightFull.PicTotalLiftLaw
import Q484.HeightFull.PicTotalPullLaw
import Q484.HeightFull.PicIdealFamilyRatio
import Q484.HeightFull.PicGeoPair
import Q484.HeightFull.PicGeoPull

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
noncomputable section
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
variable {e : C.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e] {b : K} {x : C.points}
def picTotalSrc (i : PicGeoPair e b x) : PicGeoIdeal e b :=
  ⟨i.V,i.s,i.f,i.hf,i.hs⟩

def picTotalTgt (i : PicGeoPair e b x) : PicGeoIdeal e b :=
  ⟨i.Z,i.t,i.g,i.hg,i.ht⟩

def picTotalShift (i j : PicGeoPair e b x) :=
  picGeoTranslated (pointTranslation x).left (i.W ⊓ j.W) (i.Z ⊓ j.Z)
    (fun _ h => ⟨i.k h.1,j.k h.2⟩)

variable (r : ∀ i j : PicGeoIdeal e b, Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤)ˣ)

def picTotalRatio (i j : PicGeoPair e b x) :
    Γ((i.W ⊓ j.W : C.variety.left.Opens).toScheme, ⊤)ˣ :=
  picGeoGlueUnit (C.variety.left.homOfLE (inf_le_inf i.h j.h)) (r (picTotalSrc i) (picTotalSrc j)) /
    picGeoGlueUnit (picTotalShift i j) (r (picTotalTgt i) (picTotalTgt j))

theorem picTotalRatioLaw
    (law : ∀ i j k : PicGeoIdeal e b,
      PicGeoUnitTriple i.V j.V k.V (r i j) (r i k) (r j k))
    (i j k : PicGeoPair e b x) :
    PicGeoUnitTriple i.W j.W k.W (picTotalRatio r i j) (picTotalRatio r i k) (picTotalRatio r j k) := by
  unfold picTotalRatio
  apply picTotalDivLaw
  · apply picTotalPullLaw i.W j.W k.W i.V j.V k.V _ _ _
      (law (picTotalSrc i) (picTotalSrc j) (picTotalSrc k)) (𝟙 C.variety.left)
    all_goals
      rw [Category.comp_id]
      rw [Scheme.homOfLE_ι]
  · apply picTotalPullLaw i.W j.W k.W i.Z j.Z k.Z _ _ _
      (law (picTotalTgt i) (picTotalTgt j) (picTotalTgt k)) (pointTranslation x).left
    all_goals exact picGeoTranslated_fac _ _ _ _

theorem picTotalRatio_eq (i j : PicGeoPair e b x) :
    (picTotalRatio r i j).val * (picTotalShift i j).appTop (r (picTotalTgt i) (picTotalTgt j)).val =
      (C.variety.left.homOfLE (inf_le_inf i.h j.h)).appTop (r (picTotalSrc i) (picTotalSrc j)).val := by
  exact congrArg Units.val (div_mul_cancel
    (picGeoGlueUnit (C.variety.left.homOfLE (inf_le_inf i.h j.h)) (r (picTotalSrc i) (picTotalSrc j)))
    (picGeoGlueUnit (picTotalShift i j) (r (picTotalTgt i) (picTotalTgt j))))

#print axioms picTotalRatioLaw
#print axioms picTotalRatio_eq
end
end Q484.HeightFull
