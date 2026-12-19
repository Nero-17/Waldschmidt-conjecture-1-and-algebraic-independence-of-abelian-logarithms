import Mathlib

namespace Q484.Signed
open PowerSeries

theorem katoRootImage37 {p : ℕ} [Fact p.Prime]
    {G D T L : Type*} [AddCommGroup G] [AddCommGroup D] [AddCommGroup T]
    [Field L] [CharZero L]
    [Module (PowerSeries ℤ_[p]) G] [Module (PowerSeries ℤ_[p]) D]
    (loc : G →ₗ[PowerSeries ℤ_[p]] D)
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (ι : D →+ T) (rationalCol : Fin 2 → T →+ PowerSeries L)
    (φ : ℤ_[p] →+* L)
    (compat : ∀ i x, rationalCol i (ι x) = PowerSeries.map φ (col i x))
    (z : T) (lift : ∃ (x : G) (r : ℕ), ι (loc x) = (p ^ r : ℕ) • z)
    (roots : Fin 2 → PowerSeries L) (B : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (decomp : ∀ j, roots j = rationalCol 0 z * B 0 j + rationalCol 1 z * B 1 j)
    (cross : ∀ i, roots 0 * B i 1 ≠ roots 1 * B i 0) :
    ∀ i, ∃ x, col i (loc x) ≠ 0 := by
  obtain ⟨x,r,hx⟩ := lift
  intro i
  refine ⟨x, ?_⟩
  intro hz
  have h := compat i (loc x)
  rw [hx, map_nsmul, hz, map_zero, nsmul_eq_mul] at h
  have hn : ((p ^ r : ℕ) : PowerSeries L) ≠ 0 := by
    intro he
    have ht : ((p ^ r : ℕ) : L) = 0 := by
      simpa using congrArg (PowerSeries.constantCoeff (R := L)) he
    exact (Nat.cast_ne_zero.mpr (pow_ne_zero r (Fact.out : p.Prime).ne_zero)) ht
  have hi := (mul_eq_zero.mp h).resolve_left hn
  fin_cases i
  · apply cross 1
    rw [decomp 0, decomp 1]
    change rationalCol 0 z = 0 at hi
    rw [hi]
    ring
  · apply cross 0
    rw [decomp 0, decomp 1]
    change rationalCol 1 z = 0 at hi
    rw [hi]
    ring

#print axioms katoRootImage37
end Q484.Signed
