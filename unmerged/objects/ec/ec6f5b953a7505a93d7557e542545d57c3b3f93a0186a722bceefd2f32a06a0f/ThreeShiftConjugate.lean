import Q484.MixedSlots.ThreeShiftColumn
import Q484.MixedSlots.ThreeShiftAssemble

namespace Q484.MixedSlots
open Q484.Crystal
variable {K : Type} [CommRing K] (e : Fin 6 ≃ Fin 3 × Fin 2)

def threeShiftE (R : Fin 3 → Matrix (Fin 2) (Fin 2) K) (a : Fin 3) :
    Matrix (Fin 6) (Fin 2) K :=
  Matrix.of fun i j => if (e i).1 = a then R a (e i).2 j else 0

def threeShiftP (S : Fin 3 → Matrix (Fin 2) (Fin 2) K) (a : Fin 3) :
    Matrix (Fin 2) (Fin 6) K :=
  Matrix.of fun i j => if a = (e j).1 then S a i (e j).2 else 0

theorem threeShiftConjugate
    (R S B : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (A : Matrix (Fin 2) (Fin 2) K)
    (inv : ∀ a, R a * S a = 1)
    (act : ∀ a, B a * R a = R a * A) :
    (threeShiftColumn B).submatrix e e =
      neroSquareBlock (threeShiftE e R) (threeShiftP e S) (fun _ => A) := by
  have term (a : Fin 3) : R a * (A - 1) * S a = B a - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← act, Matrix.mul_assoc, inv,
      Matrix.mul_one]
  ext i j
  rw [neroSquareBlock, Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_single (e i).1]
  · have hrow : ∀ r : Fin 2, (threeShiftE e R (e i).1 * (A - 1) : Matrix (Fin 6) (Fin 2) K) i r =
        (R (e i).1 * (A - 1)) (e i).2 r := by
      intro r
      simp [Matrix.mul_apply, threeShiftE]
    rw [Matrix.mul_apply]
    simp only [hrow, threeShiftColumn, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases h : (e i).1 = (e j).1
    · have hs : (i = j) ↔ (e i).2 = (e j).2 := by
        constructor
        · rintro rfl
          rfl
        · intro h₂
          exact e.injective (Prod.ext h h₂)
      rw [if_pos h]
      simp only [threeShiftP, Matrix.of_apply, if_pos h]
      rw [← Matrix.mul_apply, term, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
      simp only [hs]
      abel
    · have ne : i ≠ j := fun hij => h (congrArg (fun t => (e t).1) hij)
      simp [threeShiftP, Matrix.one_apply, h, ne]
  · intro a _ ha
    simp [Matrix.mul_apply, threeShiftE, Ne.symm ha]
  · simp

#print axioms threeShiftConjugate
end Q484.MixedSlots


