import Q484.Crystal.ExceptionNeroSpecialN7MarkedNat

open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {V B R : Type} [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
    [AddCommGroup R] [Module K R]

noncomputable def specialN7SrcCoordinates (a : R ≃ₗ[K] (K ⊗[k] V))
    (changeBasis : V ≃ₗ[k] B) : R ≃ₗ[K] (K ⊗[k] B) :=
  a.trans (LinearEquiv.baseChange k K V B changeBasis)

theorem specialN7SrcCoordinatesApply (a : R ≃ₗ[K] (K ⊗[k] V))
    (changeBasis : V ≃ₗ[k] B) (z : R) :
    specialN7SrcCoordinates a changeBasis z =
      changeBasis.toLinearMap.baseChange K (a z) := by
  rfl

#print axioms specialN7SrcCoordinatesApply
end Q484.Crystal.NeroFirstCopy
