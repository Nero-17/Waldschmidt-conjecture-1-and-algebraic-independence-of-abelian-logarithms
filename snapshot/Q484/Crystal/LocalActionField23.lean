import Q484.Crystal.LocalIntertwine23
import Q484.Crystal.LocalConjugate23
import Q484.Crystal.LocalAction23

namespace Q484.Crystal

theorem localActionField23 {K H V : Type*} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup V] [Module K V] (S : Subfield K) (x : H ≃ₗ[K] V)
    (b : Module.Basis (Fin 2) K H) (c : Module.Basis (Fin 2) K V)
    (P : Module.End K H) (Q : Module.End K V) (h : ∀ z, x (P z) = Q (x z))
    (hQ : ∀ i j, LinearMap.toMatrix c c Q i j ∈ S)
    (hx : ∀ i j, LinearMap.toMatrix b c x.toLinearMap i j ∈ S)
    (hd : (LinearMap.toMatrix b c x.toLinearMap).det = 1) :
    ∀ i j, LinearMap.toMatrix b b P i j ∈ S := by
  rw [localIntertwine23 x b c P Q h]
  exact (NeroFirstCopy.localConjugate23 S _ _ hQ hx hd).1

theorem localActionFieldCoords23 {K H V : Type*} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup V] [Module K V] (S : Subfield K) (x : H ≃ₗ[K] V)
    (b : Module.Basis (Fin 2) K H) (c : Module.Basis (Fin 2) K V)
    (P : Module.End K H) (Q : Module.End K V) (h : ∀ z, x (P z) = Q (x z))
    (hQ : ∀ i j, LinearMap.toMatrix c c Q i j ∈ S)
    (hx : ∀ i j, LinearMap.toMatrix b c x.toLinearMap i j ∈ S)
    (hd : (LinearMap.toMatrix b c x.toLinearMap).det = 1) :
    ∀ i j, c.repr (x (P (b i))) j ∈ S := by
  have hp := localActionField23 S x b c P Q h hQ hx hd
  apply NeroFirstCopy.localAction23 S b P x c
  · intro i j
    simpa only [LinearMap.toMatrix_apply] using hp j i
  · intro i j
    simpa only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe] using hx j i

#print axioms localActionField23
#print axioms localActionFieldCoords23
end Q484.Crystal
