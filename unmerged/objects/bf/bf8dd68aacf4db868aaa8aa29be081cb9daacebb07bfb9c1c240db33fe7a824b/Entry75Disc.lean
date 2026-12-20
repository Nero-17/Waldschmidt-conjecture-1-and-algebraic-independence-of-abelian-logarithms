import Mathlib

namespace Q484.JointCrystal
variable {D F K : Type*} [DivisionRing D] [CharZero D]
  [Field F] [Field K] [CharZero K] [Algebra F K]

theorem entry75DiscInt (x : D) (a : ℤ) (d : ℕ)
    (quad : x^2 - (a:D)*x + (d:D) = 0) (ns : ∀ q : ℚ, x ≠ ↑q) :
    a^2 ≠ 4 * (d : ℤ) := by
  intro h
  have eq : (a:D)^2 = 4 * (d:D) := by exact_mod_cast h
  have sq : ((a:D) - 2*x)^2 = 0 := by
    rw [(Int.cast_commute a (2*x)).sub_sq, eq]
    calc
      _ = 4 * (x^2 - (a:D)*x + (d:D)) := by noncomm_ring
      _ = 0 := by rw [quad, mul_zero]
  have hz := sub_eq_zero.mp (sq_eq_zero_iff.mp sq)
  apply ns ((a : ℚ) / 2)
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  exact (eq_div_iff (by norm_num : (2:D) ≠ 0)).mpr ((Commute.two_right x).eq.trans hz.symm)

theorem entry75Disc (x : D) (a : ℤ) (d : ℕ)
    (quad : x^2 - (a:D)*x + (d:D) = 0) (ns : ∀ q : ℚ, x ≠ ↑q)
    (A : Matrix (Fin 2) (Fin 2) F) (ht : A.trace = (a:F)) (hd : A.det = (d:F)) :
    (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det := by
  have t := congrArg (algebraMap F K) ht
  have b := congrArg (algebraMap F K) hd
  simp only [Matrix.trace_fin_two, map_add, map_intCast] at t
  simp only [Matrix.det_fin_two, map_sub, map_mul, map_natCast] at b
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply, t, b]
  intro h
  exact entry75DiscInt x a d quad ns (by exact_mod_cast h)

#print axioms entry75Disc
end Q484.JointCrystal
