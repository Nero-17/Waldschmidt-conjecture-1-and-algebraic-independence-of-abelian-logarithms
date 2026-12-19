import Q484.SignedFull.Comparison

namespace Q484.Signed
open PowerSeries
open scoped Matrix

/-- §8.1, 3533–3569. Localize one integral class and compare it in
the rational local group with the positive class. The two root
coordinates and the two Coleman maps use the same denominator. -/
theorem katoCommon22 {p : ℕ} [Fact p.Prime]
    {L M D T : Type*} [Field L] [AddCommGroup M] [AddCommGroup D] [AddCommGroup T]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) D]
    (φ : ℤ_[p] →+* L) (κ : M) (loc : M →ₗ[PowerSeries ℤ_[p]] D)
    (incl : D →+ T) (z : T) (r : ℕ) (clear : incl (loc κ) = (p ^ r : ℕ) • z)
    (regulator : T →+ (Fin 2 → PowerSeries L))
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (rationalCol : Fin 2 → T →+ PowerSeries L)
    (compat : ∀ i x, rationalCol i (incl x) = PowerSeries.map φ (col i x))
    (roots : Fin 2 → L) (Z V f : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hA : (A.map constantCoeff).det ≠ 0)
    (reciprocity : ∀ j, acRootSeries roots (regulator z) j = acRootSeries roots Z j)
    (signed : ∀ i, rationalCol i z = f i)
    (decomp : ∀ j, acRootSeries roots Z j = f 0 * A 0 j + f 1 * A 1 j)
    (h g : PowerSeries ℤ_[p])
    (arithmetic : ∀ i, V i * PowerSeries.map φ h =
      regulator (incl (loc κ)) i * PowerSeries.map φ g) :
    (∀ j, acRootSeries roots V j * PowerSeries.map φ h =
      acRootSeries roots (regulator (incl (loc κ))) j * PowerSeries.map φ g) ∧
    (∀ j, acRootSeries roots (regulator (incl (loc κ))) j =
      C (φ ((p : ℤ_[p]) ^ r)) * acRootSeries roots Z j) ∧
    acRootSeries roots (regulator (incl (loc κ))) =
      (fun i => PowerSeries.map φ (col i (loc κ))) ᵥ* A := by
  have scale (i : Fin 2) : regulator (incl (loc κ)) i =
      C (φ ((p : ℤ_[p]) ^ r)) * regulator z i := by
    rw [clear, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    simp only [Nat.cast_pow, map_pow, map_natCast]
  have recip (j : Fin 2) : acRootSeries roots (regulator (incl (loc κ))) j =
      C (φ ((p : ℤ_[p]) ^ r)) * acRootSeries roots Z j := by
    rw [← reciprocity j]
    simp only [acRootSeries, scale]
    ring
  refine ⟨?_, recip, ?_⟩
  · intro j
    simp only [acRootSeries]
    rw [add_mul, mul_assoc (C _) (V 1), arithmetic, arithmetic]
    ring
  · apply (reciprocity_scale_iff φ _ (acRootSeries roots Z) f
      (fun i => col i (loc κ)) A hA _ recip decomp).mp
    intro i
    rw [← compat, clear, map_nsmul, signed, nsmul_eq_mul]
    simp only [Nat.cast_pow, map_pow, map_natCast]

#print axioms katoCommon22
end Q484.Signed
