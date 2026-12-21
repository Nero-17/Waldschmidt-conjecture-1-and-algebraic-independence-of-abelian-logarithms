import Q484.Crystal.ExceptionNeroSpecialN7FourNat
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {A B E V : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    {S T : Type} [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]

theorem specialN7GenericPull
    (f : B →ₗ[k] A) (g : T →ₗ[K] S)
    (s : S ≃ₗ[K] (K ⊗[k] A)) (t : T ≃ₗ[K] (K ⊗[k] B))
    (i : A ≃ₗ[k] V) (j : B ≃ₗ[k] E)
    (generic : ∀ v, f.baseChange K (t v) = s (g v)) (v : T) :
    (i.toLinearMap.comp (f.comp j.symm.toLinearMap)).baseChange K
      (j.toLinearMap.baseChange K (t v)) =
      i.toLinearMap.baseChange K (s (g v)) := by
  rw [← generic v]
  generalize t v = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r b => simp [LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

#print axioms specialN7GenericPull
end Q484.Crystal.NeroFirstCopy
