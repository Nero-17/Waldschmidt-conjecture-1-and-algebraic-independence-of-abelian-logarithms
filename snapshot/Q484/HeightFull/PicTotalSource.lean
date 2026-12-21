import Q484.HeightFull.PicTotalObject
import Q484.HeightFull.PicIdealFromGroup
import Q484.HeightFull.PicIdealProduct
import Q484.HeightFull.PicIdealFinish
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

theorem picTotalSource (g₂ g₃ : K) (cube : ∀ C : AbelianVariety K, PicIdealMilne65 C) :
    RankStopPicSource K g₂ g₃ := by
  apply picIdealFinish g₂ g₃
  intro elliptic C e closed he image
  letI := markedArchElliptic g₂ g₃
  intro u rep x hx origin regular
  obtain ⟨r,hr,L,zero,hzero,vec,hv,represent,inc,H,hz,glue,normal,sec,sep,fin,k,knat,shift,
    p,pnat,base,bij,graph⟩ := picIdealProduct e (markedShort g₂ g₃).a₄
      (markedShort g₂ g₃).a₆ he image origin regular u rep x (cube C)
  letI := hzero
  have cover := picGeoPairCover e (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆
    he image origin regular x
  have groupLaw := picTotalObject C L zero sec
    (fun i : PicGeoPair e (markedShort g₂ g₃).a₆ x => i.W) inc H hz cover
    (picTotalRatio r) glue k knat shift p pnat base bij graph
  exact picIdealFromGroup e _ x u rep cover L zero vec hv represent inc H hz
    (picTotalRatio r) glue normal sec k knat shift p graph groupLaw

#print axioms picTotalSource
end Q484.HeightFull
