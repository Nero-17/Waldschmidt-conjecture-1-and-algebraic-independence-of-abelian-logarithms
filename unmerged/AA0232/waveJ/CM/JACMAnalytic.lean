import Mathlib

namespace Q484.JointCrystal

variable {K : Type*} [Field K] [CharZero K]

/-- Ordinary Taylor coefficients of log σ(z+q) - log σ(z) - t q.
The scalar s(exp_E q)/σ(q) of lines 1944–1950 is omitted. -/
def cmNormalizedLogCoeffs (L : ℕ → K) (t : K) : ℕ → K
  | 0 => 0
  | 1 => L 1 - t
  | n + 2 => L (n + 2)

/-- Line 1951 uses (log σ)' = ζ and ζ' = -X on the ordinary chart.
Z and X are ordinary Taylor coefficients, not unscaled derivatives. -/
theorem cmNormalizedLog_second (L Z X : ℕ → K) (t b : K)
    (hb : b = t - Z 0)
    (hL : ∀ n : ℕ, ((n + 1 : ℕ) : K) * L (n + 1) = Z n)
    (hZ : ∀ n : ℕ, ((n + 1 : ℕ) : K) * Z (n + 1) = -X n) :
    cmNormalizedLogCoeffs L t 0 = 0 ∧ cmNormalizedLogCoeffs L t 1 = -b ∧
    ∀ n : ℕ, ((n + 1 : ℕ) : K) * (((n + 2 : ℕ) : K) *
      cmNormalizedLogCoeffs L t (n + 2)) = -X n := by
  refine ⟨rfl, ?_, ?_⟩
  · have h : L 1 = Z 0 := by simpa using hL 0
    rw [cmNormalizedLogCoeffs, h, hb, neg_sub]
  · intro n
    rw [cmNormalizedLogCoeffs, hL (n + 1), hZ]

theorem cmNormalizedLog_unique (L Z X A : ℕ → K) (t b : K)
    (hb : b = t - Z 0)
    (hL : ∀ n : ℕ, ((n + 1 : ℕ) : K) * L (n + 1) = Z n)
    (hZ : ∀ n : ℕ, ((n + 1 : ℕ) : K) * Z (n + 1) = -X n)
    (h0 : A 0 = 0) (h1 : A 1 = -b)
    (hA : ∀ n : ℕ, ((n + 1 : ℕ) : K) * (((n + 2 : ℕ) : K) *
      A (n + 2)) = -X n) :
    A = cmNormalizedLogCoeffs L t := by
  obtain ⟨e0, e1, e2⟩ := cmNormalizedLog_second L Z X t b hb hL hZ
  funext n
  match n with
  | 0 => exact h0.trans e0.symm
  | 1 => exact h1.trans e1.symm
  | n + 2 =>
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hm : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    exact mul_left_cancel₀ hm (mul_left_cancel₀ hn ((hA n).trans (e2 n).symm))

end Q484.JointCrystal
