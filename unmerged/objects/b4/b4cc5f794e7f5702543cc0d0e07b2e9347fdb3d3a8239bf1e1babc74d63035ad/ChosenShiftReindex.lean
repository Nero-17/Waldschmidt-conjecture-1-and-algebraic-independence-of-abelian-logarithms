import Q484.CompareFull.TransportField
namespace Q484.CompareFull
open Q484.TraceNext
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
variable {K I G A : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
    (T Y : Type) [Fintype T] [Fintype Y] [DecidableEq T] [DecidableEq Y] (i : I)
local notation "Rows" => (Y × ((T × (I → G)) × (I → A)))
local notation "Rest" => (T × Y × ({j : I // j ≠ i} → A × G))

def chosenShiftEquiv : Rows ≃ (A × G) × Rest :=
  (originalEquiv T Y I G A).trans
    (((Equiv.refl T).prodCongr ((Equiv.refl Y).prodCongr
      (liftOneSplit (fun _ : I => A × G) i))).trans
    { toFun := fun p => (p.2.2.2,p.1,p.2.1,p.2.2.1)
      invFun := fun p => (p.2.1,p.2.2.1,p.2.2.2,p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

theorem fieldOriginalShift_as_blocks (Z : Matrix (A × G) (A × G) K) :
    let e := chosenShiftEquiv (A:=A) (G:=G) T Y i
    fieldOriginalShift T Y i Z =
      (Matrix.blockDiagonal (fun _ : Rest => Z)).submatrix e e := by
  intro e
  ext x y : 1
  let a := originalEquiv T Y I G A x
  let b := originalEquiv T Y I G A y
  have eq : (e x).2 = (e y).2 ↔
      a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ ∀ j, j ≠ i → a.2.2 j = b.2.2 j := by
    change (a.1,a.2.1,fun j : {j : I // j ≠ i} => a.2.2 j.val) =
      (b.1,b.2.1,fun j : {j : I // j ≠ i} => b.2.2 j.val) ↔ _
    simp only [Prod.mk.injEq,funext_iff,Subtype.forall]
  rw [Matrix.submatrix_apply,Matrix.blockDiagonal_apply]
  simp only [fieldOriginalShift,Matrix.of_apply,eq,ite_and]
  rfl

theorem fieldOriginalShift_mul (Z U : Matrix (A × G) (A × G) K) :
    fieldOriginalShift T Y i (Z * U) = fieldOriginalShift T Y i Z * fieldOriginalShift T Y i U := by
  simp only [fieldOriginalShift_as_blocks,Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal_mul]

theorem fieldOriginalShift_one_sub (U : Matrix (A × G) (A × G) K) :
    1 - fieldOriginalShift T Y i U = fieldOriginalShift T Y i (1-U) := by
  have one : fieldOriginalShift T Y i (1 : Matrix (A × G) (A × G) K) = 1 := by
    rw [fieldOriginalShift_as_blocks]

    rw [show (fun _ : Rest => (1 : Matrix (A × G) (A × G) K)) = 1 from rfl,
      Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]
  rw [← one]
  ext x y : 1
  simp only [fieldOriginalShift,Matrix.of_apply,Matrix.sub_apply]
  split_ifs <;> simp

#print axioms fieldOriginalShift_mul
#print axioms fieldOriginalShift_one_sub
end Q484.CompareFull



