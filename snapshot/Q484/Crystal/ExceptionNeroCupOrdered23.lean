import Mathlib

namespace Q484.Crystal.NeroFirstCopy
open Module
noncomputable section
variable {K H Z : Type} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup Z] [Module K Z]

def cupOrderedBasis23 (e : (K × K) ≃ₗ[K] H) : Basis (Fin 2) K H :=
  (Pi.basisFun K (Fin 2)).map
    ((show (Fin 2 → K) ≃ₗ[K] (K × K) from
      { toFun := fun v => (v 0, v 1)
        invFun := fun p => ![p.1,p.2]
        left_inv := by intro v; funext i; fin_cases i <;> rfl
        right_inv := by intro p; rfl
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }).trans e)

@[simp] theorem cupOrderedBasis23_zero (e : (K × K) ≃ₗ[K] H) :
    cupOrderedBasis23 e 0 = e (1,0) := by
  simp [cupOrderedBasis23, Pi.basisFun_apply]
  change ((Pi.single 0 (1 : K) : Fin 2 → K) 0, (Pi.single 0 (1 : K) : Fin 2 → K) 1) = (1,0)
  simp [Pi.single_apply]

@[simp] theorem cupOrderedBasis23_one (e : (K × K) ≃ₗ[K] H) :
    cupOrderedBasis23 e 1 = e (0,1) := by
  simp [cupOrderedBasis23, Pi.basisFun_apply]
  change ((Pi.single 1 (1 : K) : Fin 2 → K) 0, (Pi.single 1 (1 : K) : Fin 2 → K) 1) = (0,1)
  simp [Pi.single_apply]

theorem cupOrdered23 (e : (K × K) ≃ₗ[K] H) (f : Basis (Fin 2) K Z)
    (x : H ≃ₗ[K] Z) :
    (LinearMap.toMatrix (cupOrderedBasis23 e) f x.toLinearMap).det =
      f.repr (x (e (1,0))) 0 * f.repr (x (e (0,1))) 1 -
      f.repr (x (e (1,0))) 1 * f.repr (x (e (0,1))) 0 := by
  simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, cupOrderedBasis23_zero,
    cupOrderedBasis23_one, LinearEquiv.coe_coe]
  ring

#print axioms cupOrderedBasis23_zero
#print axioms cupOrderedBasis23_one
#print axioms cupOrdered23
end
end Q484.Crystal.NeroFirstCopy
