import Q484.Local.Factorial
import Q484.SignedFull.DirectFinalJetTorusBound

namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal MvPolynomial

theorem finalJetFactorial (p : ℕ) [hp : Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℕ) :
    ‖(n.factorial : K)⁻¹‖ ≤ (2:ℝ)^n := by
  rw [Q484.Local.local_inverse_factorial_norm p K n]
  by_cases hn : n = 0
  · simp [hn]
  have hp₀ := hp.out.two_le
  have hp₂ : (p:ℝ) ≤ (2:ℝ)^(p-1) := by
    have h := Nat.lt_two_pow_self (n:=p-1)
    exact_mod_cast (show p ≤ 2^(p-1) by omega)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hp₂ _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num)
    (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn).le

variable {I J S F K : Type} [Field F] [NormedField K] [Fintype J] [Fintype (Col I J)]
    [DecidableEq (Col I J)] {n : ℕ}
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J S) F)
    (e : Fin n ≃ Col I J) (a : J → ℤ)

theorem finalJetTorusPolynomial_eval_two (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (ρ : J → Fˣ) (k : Fin n → ℕ)
    (σ : F →+* K) (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K)
    {W : ℝ} {M : ℕ} (hρ : ∀ t, ‖σ (ρ t : F)‖ = 1)
    (hw : ∀ i, ‖eval₂Hom σ (manyEntries m B)
      (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i)‖ ≤ W)
    (hk : (∑ i, k i) ≤ M) :
    ‖eval₂Hom σ (manyEntries m B)
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ k)‖ ≤
      (max 1 W * 2)^M := by
  simpa only [max_eq_right (by norm_num : (1:ℝ) ≤ 2)] using
    finalJetTorusPolynomial_eval_bound curve u₀ n₀ row col χ q₀ e a ρ k σ m B hρ hw
      (fun r _ => finalJetFactorial p K r) hk

#print axioms finalJetTorusPolynomial_eval_two
end Q484.Signed.Direct
