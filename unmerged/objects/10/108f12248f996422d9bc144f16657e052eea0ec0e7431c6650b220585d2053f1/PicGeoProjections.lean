import Q484.HeightFull.PicGeoPair
import Q484.HeightFull.PicGeoIdeal
import Q484.HeightFull.PicGeoLocal
import Q484.HeightFull.PicGeoFiberEval
import Q484.HeightFull.PicGeoValid
import Q484.HeightFull.PicGeoRegular
import Q484.HeightFull.PicIdealSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
variable {e b}
#print axioms PicGeoPair
#print axioms PicGeoIdeal
#print axioms PicGeoPair.hs
#print axioms PicGeoIdeal.mk
noncomputable def PicGeoPair.sourceIdeal {x : C.points} (i : PicGeoPair e b x) : PicGeoIdeal e b :=
  PicGeoIdeal.mk i.V i.s i.f i.hf i.hs
noncomputable def PicGeoPair.targetIdeal {x : C.points} (i : PicGeoPair e b x) : PicGeoIdeal e b :=
  PicGeoIdeal.mk i.Z i.t i.g i.hg i.ht
#print PicGeoPair.sourceIdeal
#print axioms PicGeoPair.sourceIdeal
#print axioms PicGeoPair.targetIdeal
end Q484.HeightFull



