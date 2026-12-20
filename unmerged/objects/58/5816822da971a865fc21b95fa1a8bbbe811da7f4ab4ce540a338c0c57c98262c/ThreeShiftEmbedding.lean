import Q484.MixedSlots.ThreeShiftConjugate

namespace Q484.MixedSlots

variable (e : Fin 6 ≃ Fin 3 × Fin 2)

def threeShiftIn (a : Fin 3) : Matrix (Fin 6) (Fin 2) ℚ :=
  Matrix.of fun i j => if e i = (a,j) then 1 else 0

def threeShiftOut (a : Fin 3) : Matrix (Fin 2) (Fin 6) ℚ :=
  Matrix.of fun i j => if e j = (a,i) then 1 else 0

theorem threeShiftProj (a b : Fin 3) :
    threeShiftOut e a * threeShiftIn e b = if a = b then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (a,i))]
  · by_cases h : a = b <;> simp [threeShiftIn, threeShiftOut, h, Matrix.one_apply]
  · intro x _ hx
    have he : e x ≠ (a,i) := fun h => hx (e.injective (h.trans (e.apply_symm_apply _).symm))
    simp [threeShiftOut, he]
  · simp

theorem threeShiftIn_mul (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ) (a : Fin 3) :
    threeShiftIn e a * R a = threeShiftE e R a := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : (e i).1 = a
  · simp [threeShiftIn,threeShiftE,Prod.ext_iff,h]
  · simp [threeShiftIn,threeShiftE,Prod.ext_iff,h]

theorem threeShiftOut_mul (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ) (a : Fin 3) :
    S a * threeShiftOut e a = threeShiftP e S a := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : (e j).1 = a
  · simp [threeShiftOut,threeShiftP,Prod.ext_iff,h]
  · simp [threeShiftOut,threeShiftP,Prod.ext_iff,h,Ne.symm h]

theorem threeShiftTag (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ) (a : Fin 3)
    (j : Fin 6) (h : (e j).1 ≠ a) (l : Fin 2) :
    (threeShiftIn e a * R a) j l = 0 := by
  rw [threeShiftIn_mul]
  simp [threeShiftE,h]

#print axioms threeShiftProj
#print axioms threeShiftIn_mul
#print axioms threeShiftOut_mul
#print axioms threeShiftTag
end Q484.MixedSlots
