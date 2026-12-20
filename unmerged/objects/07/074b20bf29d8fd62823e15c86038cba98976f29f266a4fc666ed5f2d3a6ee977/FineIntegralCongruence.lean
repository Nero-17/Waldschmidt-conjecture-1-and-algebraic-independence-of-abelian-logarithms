import Q484.HeightFull.RankFineRestrictionBasis

open scoped Matrix
namespace Q484.Height

/-- The integral lift of the projected basis changes the fine determinant
by the square of a nonzero integer, even over the field of logarithms. -/
theorem fineIntegralCongruence {J D L : Type} [Fintype J] [DecidableEq J]
    [Field D] [Field L] [CharZero L] [Algebra D L]
    (M : Matrix J J L) (C : Matrix J J ℤ) (hc : C.det ≠ 0)
    (ht : Transcendental D M.det) :
    Transcendental D
      ((C.map (Int.castRingHom L))ᵀ * M * C.map (Int.castRingHom L)).det := by
  change Transcendental D ((((Int.castRingHom L).mapMatrix C)ᵀ * M * (Int.castRingHom L).mapMatrix C).det)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    ← RingHom.map_det]
  change Transcendental D (((C.det : L) * M.det) * (C.det : L))
  have hn : (C.det : L) ≠ 0 := by exact_mod_cast hc
  have ha : IsAlgebraic D (C.det : L) := by
    simpa using (isAlgebraic_algebraMap (R := D) (A := L) (C.det : D))
  intro h
  apply ht
  have he : (((C.det : L) * M.det) * (C.det : L)) / ((C.det : L) * C.det) =
      M.det := by field_simp
  rw [← he]
  exact IsAlgebraic.div h (ha.mul ha)

#print axioms fineIntegralCongruence
end Q484.Height


