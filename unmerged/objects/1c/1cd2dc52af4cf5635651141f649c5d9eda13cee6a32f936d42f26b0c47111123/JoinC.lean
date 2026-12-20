import C

namespace Q484.NeroC
open Module
variable {K I J M N : Type} [Field K] [Fintype I] [Fintype J] [Fintype M] [Fintype N]
  [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]

def block (P : Matrix I M K) (Q : Matrix J N K) :
    (M × N → K) →ₗ[K] (I × J → K) where
  toFun x ij := (P * Matrix.of (fun m n => x (m,n)) * Q.transpose) ij.1 ij.2
  map_add' x y := by
    funext ij
    change (P * (Matrix.of (fun m n => x (m,n)) + Matrix.of (fun m n => y (m,n))) * Q.transpose) ij.1 ij.2 = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' a x := by
    funext ij
    change (P * (a • Matrix.of (fun m n => x (m,n))) * Q.transpose) ij.1 ij.2 = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem applyFamily {R D T : Type} [Nonempty R]
    (P : Matrix I M K) (Q : Matrix J N K) (A : R → D → Matrix I J K)
    (hc : ∀ a d j, ∃ x, P.mulVec x = fun i => A a d i j)
    (hr : ∀ a d i, ∃ y, Q.mulVec y = fun j => A a d i j)
    (slot : R × Fin (finrank K (LinearMap.ker (block P Q))) ↪ T) :
    ∃ (x : R → D → M × N → K) (u : R → T → M × N → K),
      (∀ a d, block P Q (x a d) = fun ij => A a d ij.1 ij.2) ∧
      (∀ a t, block P Q (u a t) = 0) ∧
      LinearMap.ker (block P Q) ≤ Submodule.span K (Set.range fun z : R × T => u z.1 z.2) := by
  refine Q484.Crystal.exceptionFourMultiplicityLift (block P Q)
    (fun a d ij => A a d ij.1 ij.2) ?_ slot
  intro a d
  obtain ⟨H, hH⟩ := factor P Q (A a d) (hc a d) (hr a d)
  refine ⟨fun mn => H mn.1 mn.2, ?_⟩
  rw [hH]
  rfl

#print axioms applyFamily
end Q484.NeroC
