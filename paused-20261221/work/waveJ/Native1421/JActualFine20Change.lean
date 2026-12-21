import Mathlib
namespace Q484.Height
open scoped Matrix
variable {K L V I : Type} [Field K] [Field L] [Algebra K L]
    [CharZero L] [Fintype I] [DecidableEq I] [AddCommGroup V] [Module L V]

theorem fine20GramChange (B : LinearMap.BilinForm L V) (v : I → V) (C : Matrix I I L) :
    (Matrix.of fun i j => B (∑ k, C i k • v k) (∑ l, C j l • v l)) =
      C * (Matrix.of fun i j => B (v i) (v j)) * Cᵀ := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem fine20IntegralChangeTranscendental (M : Matrix I I L) (C : Matrix I I ℤ)
    (hc : C.det ≠ 0) (ht : Transcendental K M.det) :
    Transcendental K ((Int.castRingHom L).mapMatrix C * M *
      ((Int.castRingHom L).mapMatrix C)ᵀ).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det]
  change Transcendental K ((C.det : L) * M.det * (C.det : L))
  have hz : (C.det : K) ≠ 0 := by
    intro h
    have hh := congrArg (algebraMap K L) h
    rw [map_intCast, map_zero] at hh
    exact (Int.cast_ne_zero.mpr hc) hh
  rw [mul_right_comm]
  have he : (C.det : L) * (C.det : L) = algebraMap K L ((C.det : K) * (C.det : K)) := by
    rw [map_mul, map_intCast]
  rw [he, ← Algebra.smul_def]
  intro ha
  exact ht (ha.of_smul (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hz hz)))
end Q484.Height
