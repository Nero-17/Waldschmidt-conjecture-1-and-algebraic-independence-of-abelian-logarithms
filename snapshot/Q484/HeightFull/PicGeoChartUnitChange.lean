import Q484.HeightFull.PicGeoChartUnit
import Q484.HeightFull.PicTotalChange
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

theorem picGeoChartUnitChange {K : Type} [Field K] (C : AbelianVariety K)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    [IsClosedImmersion zero] (sec : zero ≫ L.hom = 𝟙 _)
    (U V : C.variety.left.Opens) (w : Γ((U ⊓ V : C.variety.left.Opens).toScheme, ⊤)ˣ)
    (i : 𝔸(Unit; U.toScheme) ⟶ L.left) (j : 𝔸(Unit; V.toScheme) ⟶ L.left)
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι L.hom)
    (G : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι L.hom)
    (hu : U.ι ≫ zero = homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ i)
    (hv : V.ι ≫ zero = homOfVector (𝟙 V.toScheme) (fun _ : Unit => 0) ≫ j)
    (glue : picGeoGlueSwap U V w ≫ picGeoGlueFirst V U ≫ j = picGeoGlueFirst U V ≫ i)
    {X : Scheme.{0}} (x : X ⟶ (U ⊓ V : C.variety.left.Opens).toScheme)
    (p : X ⟶ U.toScheme) (q : X ⟶ V.toScheme)
    (hp : x ≫ (U ⊓ V : C.variety.left.Opens).ι = p ≫ U.ι)
    (hq : x ≫ (U ⊓ V : C.variety.left.Opens).ι = q ≫ V.ι)
    (a : Γ(X, ⊤)ˣ) :
    (picGeoChartUnit C L zero sec U i H hu p a).val =
      (picGeoChartUnit C L zero sec V j G hv q (picGeoGlueUnit x w * a)).val := by
  apply (cancel_mono (picIdealInc C L zero).left).mp
  rw [picGeoChartUnit_fac,picGeoChartUnit_fac]
  exact picTotalChange U V w i j glue x p q hp hq a.val

#print axioms picGeoChartUnitChange
end Q484.HeightFull
