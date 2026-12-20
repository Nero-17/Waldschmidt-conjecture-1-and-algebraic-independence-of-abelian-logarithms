import Q484.SingleCrystal.CyclicFrobenius

namespace Q484.Signed
open Module
set_option maxHeartbeats 1200000
theorem stationTraceDet {L W Mcr : Type} [Field L] [CharZero L]
    [AddCommGroup W] [Module L W] [AddCommGroup Mcr] [Module L Mcr]
    (p : ℕ) [Fact p.Prime] (aₚ : ℤ) (ιp : ℚ_[p] →+* L)
    (s : Basis (Fin 2) L W) (v : W →ₗ[L] W)
    (r : Basis (Fin 2) L Mcr) (eCmp : Mcr ≃ₗ[L] W) (fcr : Mcr →ₗ[L] Mcr)
    (comm : ∀ x, v (eCmp x) = eCmp (fcr x))
    (Mf : Matrix (Fin 2) (Fin 2) ℚ_[p])
    (hm : ∀ i j, s.repr (((p : L)⁻¹ • v) (s j)) i = ιp (Mf i j))
    (ht : Mf.trace = (aₚ : ℚ_[p]) / p) (hdet : Mf.det = 1 / (p : ℚ_[p])) :
    (LinearMap.toMatrix r r fcr).trace = (aₚ : L) ∧
    (LinearMap.toMatrix r r fcr).det = (p : L) := by
  have hp : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he : LinearMap.toMatrix r r fcr = LinearMap.toMatrix (r.map eCmp) (r.map eCmp) v := by
    ext i j
    simp [LinearMap.toMatrix_apply, comm]
  have hs : ∀ i j, LinearMap.toMatrix s s v i j = (p : L) * ιp (Mf i j) := by
    intro i j
    rw [← hm]
    simp [LinearMap.toMatrix_apply, ← mul_assoc, hp]
  haveI : FiniteDimensional L W := Module.Finite.of_basis s
  rw [he, ← LinearMap.trace_eq_matrix_trace (b := r.map eCmp) (f := v), LinearMap.trace_eq_matrix_trace (b := s) (f := v),
    LinearMap.det_toMatrix, ← LinearMap.det_toMatrix s]
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hdet
  replace ht := congrArg ιp ht
  replace hdet := congrArg ιp hdet
  simp only [map_add, map_sub, map_mul, map_div₀, map_natCast, map_intCast, map_one] at ht hdet
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [hs]
  constructor
  · rw [← mul_add, ht]
    field_simp
  · calc
      _ = (p : L)^2 * (ιp (Mf 0 0) * ιp (Mf 1 1) - ιp (Mf 0 1) * ιp (Mf 1 0)) := by ring
      _ = _ := by rw [hdet]; field_simp

#print axioms stationTraceDet
end Q484.Signed


