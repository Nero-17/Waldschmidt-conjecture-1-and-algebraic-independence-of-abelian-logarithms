import Q484.Height.BettiOrientation

namespace Q484.JointCrystal
open Q484.Height

theorem windowOrientation (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det) :
    (-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    E = (-E 0 1) • (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℤ) ∧ E.det = 1 := by
  have diag : ∀ i, E i i = 0 := by
    intro i
    have := skew i i
    omega
  have h := betti_sign E diag skew unit
  refine ⟨h, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diag, skew 1 0]
  · rw [Matrix.det_fin_two, diag, diag, skew 1 0]
    rcases h with h | h <;> have : E 0 1 = _ := neg_eq_iff_eq_neg.mp h <;> rw [this] <;> norm_num

theorem windowOrientationChange {R : Type*} [CommRing R]
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (A : Matrix (Fin 2) (Fin 2) R) :
    A.transpose * E.map (Int.castRingHom R) * A =
      A.det • E.map (Int.castRingHom R) := by
  rw [(windowOrientation E skew unit).2.1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

#print axioms windowOrientation
#print axioms windowOrientationChange
end Q484.JointCrystal
