import Q484.Crystal.Conjugacy
import Q484.Crystal.TraceDet

namespace Q484.Crystal
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem n26Orbit (A : Matrix (Fin 2) (Fin 2) K)
    (hsep : A.trace ^ 2 ≠ 4 * A.det) :
    {B : Matrix (Fin 2) (Fin 2) K | B.trace = A.trace ∧ B.det = A.det} =
      (fun P : Matrix (Fin 2) (Fin 2) K => P * A * P⁻¹) '' {P | P.det = 1} := by
  ext B
  constructor
  · rintro ⟨ht, hd⟩
    exact sl2_conjugacy A B ht.symm hd.symm hsep
  · rintro ⟨P, hP, rfl⟩
    change P.det = 1 at hP
    have hi : IsUnit P.det := hP.symm ▸ isUnit_one
    constructor
    · rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul P hi, one_mul]
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hP, Ring.inverse_one, one_mul, mul_one]

theorem n26OrbitDistinct (A : Matrix (Fin 2) (Fin 2) K) (x y : K)
    (hne : x ≠ y) (ht : A.trace = x + y) (hd : A.det = x * y) :
    {B : Matrix (Fin 2) (Fin 2) K | B.trace = x + y ∧ B.det = x * y} =
      (fun P : Matrix (Fin 2) (Fin 2) K => P * A * P⁻¹) '' {P | P.det = 1} := by
  have hs : A.trace ^ 2 ≠ 4 * A.det := by
    rw [ht, hd]
    intro h
    apply pow_ne_zero 2 (sub_ne_zero.mpr hne)
    linear_combination h
  simpa only [ht, hd] using n26Orbit A hs

#print axioms n26OrbitDistinct
end Q484.Crystal
