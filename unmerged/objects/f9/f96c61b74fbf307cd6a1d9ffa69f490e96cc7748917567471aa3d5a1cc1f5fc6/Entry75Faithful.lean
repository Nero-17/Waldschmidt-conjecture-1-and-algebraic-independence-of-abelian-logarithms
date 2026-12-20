import Q484.JointCrystal.Entry75Disc
import Q484.JointCrystal.Entry75DiscMatrix

namespace Q484.JointCrystal
variable {D F K : Type*} [DivisionRing D] [CharZero D]
  [Field F] [Field K] [CharZero K] [Algebra F K]

theorem entry75Faithful (ρ : D →+* Matrix (Fin 2) (Fin 2) F)
    (x : D) (a : ℤ) (d : ℕ) (ht : (ρ x).trace = (a:F)) (hd : (ρ x).det = (d:F)) :
    x^2 - (a:D)*x + (d:D) = 0 := by
  apply ρ.injective
  rw [map_add, map_sub, map_pow, map_mul, map_intCast, map_natCast, map_zero]
  have h := entry75DiscMatrix a d (ρ x) ht hd
  rw [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul, zsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  exact h

theorem entry75FaithfulDisc (ρ : D →+* Matrix (Fin 2) (Fin 2) F)
    (x : D) (a : ℤ) (d : ℕ) (ns : ∀ q : ℚ, x ≠ ↑q)
    (ht : (ρ x).trace = (a:F)) (hd : (ρ x).det = (d:F)) :
    ((ρ x).map (algebraMap F K)).trace ^ 2 ≠ 4 * ((ρ x).map (algebraMap F K)).det :=
  entry75Disc x a d (entry75Faithful ρ x a d ht hd) ns (ρ x) ht hd

#print axioms entry75FaithfulDisc
end Q484.JointCrystal
