import JYNSevenGen
open scoped TensorProduct
namespace Q484.Main

theorem jzRestrictedCoordinates {K A B C ι κ : Type*}
    [Field K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (x : ι → A) (y : κ → B)
    (hx : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (hy : Function.Surjective (MvPolynomial.aeval (R := K) y))
    (l : A →ₐ[K] C) (r : B →ₐ[K] C)
    (hm : Function.Surjective
      (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _))) :
    Function.Surjective (MvPolynomial.aeval (R := K)
      (Sum.elim (fun i => l (x i)) (fun j => r (y j)))) := by
  simpa only [Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul] using
    jyJointCoordinates x y hx hy
      (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)) hm

#print axioms jzRestrictedCoordinates
end Q484.Main
