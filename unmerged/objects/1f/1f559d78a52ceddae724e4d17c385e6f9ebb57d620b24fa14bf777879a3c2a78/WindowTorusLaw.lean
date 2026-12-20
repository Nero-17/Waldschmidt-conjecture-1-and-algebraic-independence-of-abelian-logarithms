import Q484.SingleCrystal.WindowTorusGroup
import Q484.JointCrystal.CurveFieldTorus
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal.WindowTorus
open Q484.Mixed
attribute [local instance] group
set_option maxHeartbeats 900000

theorem point_one (K R J : Type) [Field K] [CommRing R] [Algebra K R] :
    schemeTorusPoints K R J (fun _ => 1) = 1 := by
  apply (pointEquiv K J _).injective
  change _ = pointEquiv K J _ (toUnit _ ≫ identityPoint K J)
  rw [one_apply]
  funext j
  rw [affine]
  exact map_one _

theorem point_mul (K R J : Type) [Field K] [CommRing R] [Algebra K R] (x y : J → Rˣ) :
    schemeTorusPoints K R J (fun j => x j * y j) =
      schemeTorusPoints K R J x * schemeTorusPoints K R J y := by
  apply (pointEquiv K J _).injective
  change _ = pointEquiv K J _ (lift (schemeTorusPoints K R J x) (schemeTorusPoints K R J y) ≫ multiply K J)
  rw [mul_apply, lift_fst, lift_snd]
  funext j
  rw [Pi.mul_apply, affine, affine, affine, map_mul]

theorem law (K : Type) [Field K] : CurveFieldTorusLaw K where
  one F _ _ := point_one K F Unit
  mul F _ _ t u := point_mul K F Unit (fun _ => t) (fun _ => u)

#print axioms law
end Q484.JointCrystal.WindowTorus
