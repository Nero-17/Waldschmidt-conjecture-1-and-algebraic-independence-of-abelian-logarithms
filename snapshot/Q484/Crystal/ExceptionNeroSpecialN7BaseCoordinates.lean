import Q484.Crystal.ExceptionNeroSpecialN7MarkedNat

open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {E V U R : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U] [AddCommGroup R] [Module K R]

theorem specialN7BaseCoordinates (a : U ≃ₗ[k] V) (b : U ≃ₗ[k] E)
    (z : K ⊗[k] U) :
    (b.symm.trans a).toLinearMap.baseChange K (b.toLinearMap.baseChange K z) =
      a.toLinearMap.baseChange K z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r u =>
    simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem specialN7BaseCoordinatesGeneric (a : U ≃ₗ[k] V) (b : U ≃ₗ[k] E)
    (compare : R ≃ₗ[K] (K ⊗[k] U))
    (left : R ≃ₗ[K] (K ⊗[k] V)) (right : R ≃ₗ[K] (K ⊗[k] E))
    (ha : ∀ v, left v = a.toLinearMap.baseChange K (compare v))
    (hb : ∀ v, right v = b.toLinearMap.baseChange K (compare v)) :
    ∀ v, (b.symm.trans a).toLinearMap.baseChange K (right v) = left v := by
  intro v
  rw [ha, hb]
  exact specialN7BaseCoordinates a b (compare v)

#print axioms specialN7BaseCoordinatesGeneric
end Q484.Crystal.NeroFirstCopy
