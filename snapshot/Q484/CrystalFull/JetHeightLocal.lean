import Q484.CrystalFull.JetDerivationNorm
import Q484.CrystalFull.JetDegree

namespace Q484.CrystalFull
open MvPolynomial
variable {I K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem transportPolynomial_local_bound
    (D : Derivation K (MvPolynomial I K) (MvPolynomial I K))
    {A M T : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (h : ∀ i d, ‖(D (X i)).coeff d‖ ≤ A)
    (ht : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ T^n)
    (P : MvPolynomial I K) (hp : ∀ d, ‖P.coeff d‖ ≤ M)
    (u : K) (H : ℕ) (d : I →₀ ℕ) :
    ‖(transportPolynomial D P u H).coeff d‖ ≤ (max 1 (‖u‖*T*A))^H*M := by
  classical
  have hi (n : ℕ) : ∀ m, ‖(D^[n] P).coeff m‖ ≤ A^n*M := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact horizontal_coeff_bound D ha (mul_nonneg (pow_nonneg ha _) hm) h _ ih
  have hT : 0 ≤ T := by simpa using (norm_nonneg _).trans (ht 1)
  have h1 : 1 ≤ max 1 (‖u‖*T*A) := le_max_left _ _
  rw [transportPolynomial, MvPolynomial.coeff_sum, ← mul_one ‖_‖]
  apply jet_sum_weight _ _ zero_le_one (mul_nonneg (pow_nonneg (zero_le_one.trans h1) _) hm)
  intro n hn
  rw [mul_one,coeff_C_mul,div_eq_mul_inv,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (‖u‖^n*T^n)*(A^n*M) := mul_le_mul
      (mul_le_mul_of_nonneg_left (ht n) (by positivity)) (hi n d) (norm_nonneg _) (by positivity)
    _ = (‖u‖*T*A)^n*M := by simp only [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (le_max_right 1 _) n).trans
        (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))) hm

end Q484.CrystalFull
