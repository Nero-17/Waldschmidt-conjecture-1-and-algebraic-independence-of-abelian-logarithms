import Mathlib

namespace Q484.JointCrystal
variable {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]

theorem entry75IntegralDisc (A : Matrix (Fin 2) (Fin 2) F) (t : ℤ) (d : ℕ)
    (ht : A.trace = (t:F)) (hd : A.det = (d:F))
    (hn : ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0) :
    (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det := by
  have tr := congrArg (algebraMap F K) ht
  have de := congrArg (algebraMap F K) hd
  simp only [Matrix.trace_fin_two, map_add, map_intCast] at tr
  simp only [Matrix.det_fin_two, map_sub, map_mul, map_natCast] at de
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply, tr, de]
  intro h
  have eq : t^2 = 4 * (d : ℤ) := by exact_mod_cast h
  have ev : 2 ∣ t := by
    by_contra ne
    have odd : t = 2 * (t / 2) + 1 := by omega
    have hz : t^2 = 4 * ((t / 2)^2 + t / 2) + 1 := by
      nth_rw 1 [odd]
      ring
    omega
  obtain ⟨n, rfl⟩ := ev
  have sq : (d : ℤ) = n^2 := by nlinarith
  have ds : (d : F) = (n : F)^2 := by exact_mod_cast sq
  apply hn n
  rw [ds] at hd
  push_cast at ht
  have shift : (A - (n : Matrix (Fin 2) (Fin 2) F)).det =
      A.det - (n:F) * A.trace + (n:F)^2 := by
    rw [← zsmul_one n, ← Int.cast_smul_eq_zsmul F n]
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply]
    ring
  rw [shift, ht, hd]
  ring

#print axioms entry75IntegralDisc
end Q484.JointCrystal
