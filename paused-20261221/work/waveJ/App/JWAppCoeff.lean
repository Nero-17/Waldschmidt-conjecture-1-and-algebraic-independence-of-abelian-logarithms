import JUAppPoly
import JVAppCoeff

namespace Q484
open Polynomial
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {z f : ι → ℂ}
  {δ B M : ℝ}

theorem jwAppBasisCoeff (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ B) {i : ι} (hi : i ∈ s) (n : ℕ) :
    ‖(∏ k ∈ s.erase i, (X - C (z k)) * C ((z i - z k)⁻¹)).coeff n‖ ≤
      ((1 + B) / δ) ^ (s.card - 1) := by
  have hB := (norm_nonneg _).trans (hz i hi)
  rw [Finset.prod_mul_distrib, ← map_prod, coeff_mul_C, norm_mul, norm_prod,
    ← Finset.card_erase_of_mem hi, div_eq_mul_inv, mul_pow]
  refine mul_le_mul (jvAppCoeffProd _ z (fun k hk =>
    hz k (Finset.mem_erase.mp hk).2) n) ?_ (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  calc
    _ ≤ ∏ _k ∈ s.erase i, δ⁻¹ := by
      have hprod (t : Finset ι) (ht : t ⊆ s.erase i) :
          (∏ k ∈ t, ‖(z i - z k)⁻¹‖) ≤ ∏ _k ∈ t, δ⁻¹ := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert k t hk ih =>
          obtain ⟨hki, hks⟩ := Finset.mem_erase.mp (ht (Finset.mem_insert_self k t))
          rw [Finset.prod_insert hk, Finset.prod_insert hk]
          refine mul_le_mul ?_ (ih (fun a ha => ht (Finset.mem_insert_of_mem ha)))
            (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
          rw [norm_inv]
          simpa only [one_div] using one_div_le_one_div_of_le hδ (hsep i hi k hks (Ne.symm hki))
      exact hprod _ (fun _ h => h)
    _ = _ := by rw [Finset.prod_const]

theorem jwAppCoeff (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (n : ℕ) :
    ‖(juAppPolynomial s z f).coeff n‖ ≤
      s.card * (M * ((1 + B) / δ) ^ (s.card - 1)) := by
  have hsum (t : Finset ι) (ht : t ⊆ s) :
      ‖(∑ i ∈ t, C (f i) * ∏ k ∈ s.erase i,
        (X - C (z k)) * C ((z i - z k)⁻¹)).coeff n‖ ≤
        t.card * (M * ((1 + B) / δ) ^ (s.card - 1)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hit ih =>
      have hi := ht (Finset.mem_insert_self i t)
      rw [Finset.sum_insert hit, coeff_add, coeff_C_mul, Finset.card_insert_of_notMem hit,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _ : ℝ)]
      refine (norm_add_le _ _).trans (add_le_add ?_ (ih (fun a ha =>
        ht (Finset.mem_insert_of_mem ha))))
      rw [norm_mul]
      exact mul_le_mul (hf i hi) (jwAppBasisCoeff hδ hsep hz hi n)
        (norm_nonneg _) ((norm_nonneg _).trans (hf i hi))
  exact hsum s (fun _ h => h)

theorem jwAppFactorial (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ M)
    {n : ℕ} (hn : n < s.card) :
    ‖(n.factorial : ℂ) * (juAppPolynomial s z f).coeff n‖ ≤
      ((s.card - 1).factorial : ℝ) *
        (s.card * (M * ((1 + B) / δ) ^ (s.card - 1))) := by
  rw [norm_mul, Complex.norm_natCast]
  refine mul_le_mul ?_ (jwAppCoeff hδ hsep hz hf n) (norm_nonneg _) (by positivity)
  exact_mod_cast Nat.factorial_le (show n ≤ s.card - 1 by omega)

end Q484
