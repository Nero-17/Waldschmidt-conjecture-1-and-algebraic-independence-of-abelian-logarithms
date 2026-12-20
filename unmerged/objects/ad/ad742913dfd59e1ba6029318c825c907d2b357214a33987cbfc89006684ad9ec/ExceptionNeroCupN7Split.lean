import Q484.Crystal.ExceptionNeroCupN7Refine
import Q484.Crystal.CechLocal

namespace Q484.Crystal.NeroFirstCopy
universe u
variable {R C T V S : Type u} [CommRing R] [CommRing C] [CommRing T]
  [CommRing V] [CommRing S] [Algebra R C] [Algebra R T] [Algebra R V] [Algebra R S]
  [Algebra C T] [Algebra C V] [Algebra C S] [Algebra T S] [Algebra V S]
  [IsScalarTower R C T] [IsScalarTower R T S] [IsScalarTower R V S]
  [IsScalarTower C T S] [IsScalarTower C V S]
set_option maxHeartbeats 2000000

theorem cupN7_split (t c : C) (cop : IsCoprime t c)
    [IsLocalization.Away t T] [IsLocalization.Away c V] [IsLocalization.Away (t*c) S]
    (res : T →ₗ[R] R) (vanish : ∀ x : C, res (algebraMap C T x) = 0)
    (δ : Derivation R S S) (δT : Derivation R T T) (δV : Derivation R V V)
    (hi : ∀ x, δ (algebraMap T S x) = algebraMap T S (δT x))
    (hj : ∀ v, δ (algebraMap V S v) = algebraMap V S (δV v))
    (ex : ∀ x, res (δT x) = 0) :
    ∃ F : S →ₗ[R] R, (∀ x, F (algebraMap T S x) = res x) ∧
      (∀ v, F (algebraMap V S v) = 0) ∧ (∀ z, F (δ z) = 0) ∧
      ∀ G : S →ₗ[R] R, (∀ x, G (algebraMap T S x) = res x) →
        (∀ v, G (algebraMap V S v) = 0) → G = F := by
  let l := IsScalarTower.toAlgHom C T S
  let r := IsScalarTower.toAlgHom C V S
  refine cupN7_refine (IsScalarTower.toAlgHom R T S).toLinearMap
    (IsScalarTower.toAlgHom R V S).toLinearMap (IsScalarTower.toAlgHom R C T).toLinearMap
    res ?_ ?_ vanish δ δT δV hi hj ex
  · intro x v h
    obtain ⟨b,⟨e,_⟩,_⟩ := cech_glue t c cop l r x v h
    exact ⟨b,e⟩
  · intro z
    obtain ⟨x,v,e⟩ := cech_surjective t c cop l r z
    exact ⟨x,v,e.symm⟩

end Q484.Crystal.NeroFirstCopy
