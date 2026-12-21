import Q484.SignedFull.Corrected

namespace Q484.Signed
open PowerSeries
variable {L : Type*} [Field L]

private theorem katoInitialProduct39 (f b : PowerSeries L) (n : ℕ)
    (low : ∀ k < n, coeff k f = 0) :
    coeff n (f * b) = coeff n f * constantCoeff b := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · simp
  rintro ⟨i,j⟩ hij hne
  have he : i + j = n := by simpa using hij
  have hi : i < n := by
    by_contra! h
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  exact mul_eq_zero_of_left (low i hi) _

theorem katoInitialCross39 (ρ : Fin 2 → L) (Z : Fin 2 → PowerSeries L)
    (B : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (n : ℕ) (low : ∀ k < n, signedRowCoeff k Z = 0)
    (v : Fin 2 → L) (a : L) (ha : a ≠ 0)
    (lead : signedRowCoeff n Z = a • v)
    (sep : ∀ i, (v 0 + ρ 0 * v 1) * constantCoeff (B i 1) ≠
      (v 0 + ρ 1 * v 1) * constantCoeff (B i 0)) :
    ∀ i, acRootSeries ρ Z 0 * B i 1 ≠ acRootSeries ρ Z 1 * B i 0 := by
  have vanish (j : Fin 2) (k : ℕ) (hk : k < n) :
      coeff k (acRootSeries ρ Z j) = 0 := by
    change signedRowCoeff k (acRootSeries ρ Z) j = 0
    rw [acRootSeriesCoeff, low k hk]
    simp
  have initial (j : Fin 2) : coeff n (acRootSeries ρ Z j) =
      a * (v 0 + ρ j * v 1) := by
    change signedRowCoeff n (acRootSeries ρ Z) j = _
    rw [acRootSeriesCoeff, lead, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  intro i h
  have e := congrArg (coeff (R := L) n) h
  rw [katoInitialProduct39 _ _ n (vanish 0), katoInitialProduct39 _ _ n (vanish 1),
    initial, initial, mul_assoc, mul_assoc] at e
  exact sep i (mul_left_cancel₀ ha e)

theorem katoArithmeticCross39 (ρ : Fin 2 → L) (Y Z : Fin 2 → PowerSeries L)
    (B : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    {h g : PowerSeries L} (hh : h ≠ 0) (fraction : ∀ i, Y i * h = Z i * g)
    (r : ℕ) (low : ∀ k < r, signedRowCoeff k Y = 0)
    (ac : signedRowCoeff r Y ≠ 0)
    (sep : ∀ i, (signedRowCoeff r Y 0 + ρ 0 * signedRowCoeff r Y 1) * constantCoeff (B i 1) ≠
      (signedRowCoeff r Y 0 + ρ 1 * signedRowCoeff r Y 1) * constantCoeff (B i 0)) :
    ∀ i, acRootSeries ρ Z 0 * B i 1 ≠ acRootSeries ρ Z 1 * B i 0 := by
  obtain ⟨n,hn,hz⟩ := direction_analytic_initial Y Z hh fraction r ac
  obtain ⟨a,ha,lead⟩ := direction_initial_scale Y Z hh fraction r n low hn ac hz
  exact katoInitialCross39 ρ Z B n hn (signedRowCoeff r Y) a ha lead sep

#print axioms katoInitialCross39
#print axioms katoArithmeticCross39
end Q484.Signed
