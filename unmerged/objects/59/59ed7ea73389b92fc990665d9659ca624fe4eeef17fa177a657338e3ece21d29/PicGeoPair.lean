import Q484.HeightFull.PicGeoAtlas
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
structure PicGeoPair (x : BK) where
  V : C.variety.left.Opens
  Z : C.variety.left.Opens
  s : E → ℂ
  t : E → ℂ
  f : Γ((vectorOpen C V).left, ⊤)
  g : Γ((vectorOpen C Z).left, ⊤)
  hf : ∀ x y, x * f = y * f → x = y
  hg : ∀ x y, x * g = y * g → x = y
  hs : PicGeoValid e b V s f
  ht : PicGeoValid e b Z t g
  W : C.variety.left.Opens
  h : W ≤ V
  k : W ≤ ((pointTranslation x).left ⁻¹ᵁ Z)

variable {e b} {x : BK}

structure PicGeoTriv (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (b : K) (x : BK) (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) where
  localCoord : ∀ i : PicGeoPair e b x, PicGeoLocal L.hom i.W.ι
  origin : ∀ i, (((localCoord i).coord (𝟙 i.W.toScheme)).symm 0).val = i.W.ι ≫ zero

end Q484.HeightFull
