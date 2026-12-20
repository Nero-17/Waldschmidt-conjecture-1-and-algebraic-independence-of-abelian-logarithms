import Q484.HeightFull.ActualPicSource
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
open Q484.Signed Q484.HeightGrid Q484.Crystal Q484.HeightFull.MarkedArchClassical
attribute [local instance] sectionAlgebra Q484.JointCrystal.WindowTorus.group
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

/-- Only the origin ideal on the given plane curve is used. -/
theorem actualPolarCubeOfMilne (g₂ g₃ : K)
    (milne : ∀ C : AbelianVariety K, PicIdealMilne65 C) :
    ActualPolarCube g₂ g₃ := by
  intro elliptic C e closed he image
  letI := markedArchElliptic g₂ g₃
  intro u rep x hx origin regular r hr
  let a := (markedShort g₂ g₃).a₄
  let b := (markedShort g₂ g₃).a₆
  have law (i j k : PicGeoIdeal e b) :
      PicGeoUnitTriple i.V j.V k.V (r i j) (r i k) (r j k) :=
    picTotalLiftLaw i.V j.V k.V _ _ _
      (picIdealFamilyTriple e b u rep regular r hr i j k)
  exact milne C e b r (picGeoIdealCover e a b he image origin regular) law x

#print axioms actualPolarCubeOfMilne
end Q484.HeightFull
