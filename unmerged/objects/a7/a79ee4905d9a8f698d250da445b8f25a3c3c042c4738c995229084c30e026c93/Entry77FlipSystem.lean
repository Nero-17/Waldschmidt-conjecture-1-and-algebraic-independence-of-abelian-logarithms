import Q484.Katz.Entry77Invariants
namespace Q484.Katz
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 800000

theorem entry77FlipSystem (D : R →+ R) (s : R)
    (A B Y : Matrix (Fin 2) (Fin 2) R)
    (h : s • A = entry77Flip * B * entry77Flip) (hy : Y.map D = A * Y) :
    (entry77Flip * Y * entry77Flip).map (s • D : R →+ R) =
      B * (entry77Flip * Y * entry77Flip) := by
  have inv : (entry77Flip : Matrix (Fin 2) (Fin 2) R) * entry77Flip = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [entry77Flip, Matrix.mul_apply, Fin.sum_univ_two]
  have hmap : (entry77Flip * Y * entry77Flip).map (s • D : R →+ R) =
      entry77Flip * (s • Y.map D) * entry77Flip := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [entry77Flip, Matrix.mul_apply, Fin.sum_univ_two,Matrix.vecMul,dotProduct]
  rw [hmap,hy,← Matrix.smul_mul,h,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,inv,one_mul]
  simp only [Matrix.mul_assoc]

#print axioms entry77FlipSystem
end Q484.Katz
