import Q484Recovery136Cond
import JMapHeightN15Mark

namespace Q484.N15
open MvPolynomial

theorem clearMarkedActual {I A σ : Type*} [Finite I] [AddCommGroup A]
    (mark : I → A) (disk : I → AddSubgroup A)
    (localChoice : ∀ i, ∃ n : ℕ, 0 < n ∧ n • mark i ∈ disk i) :
    ∃ c : ℕ, 0 < c ∧
      (∀ i, c • mark i ∈ disk i ∧ ∀ n : ℕ, c ∣ n → n • mark i ∈ disk i) ∧
      ∀ (r : ℕ) (f : MvPolynomial σ ℤ), f ≠ 0 → f.totalDegree ≤ r →
        (clearMarked c r f).support = f.support ∧ clearMarked c r f ≠ 0 ∧
        (clearMarked c r f).totalDegree = f.totalDegree ∧
        (clearMarked c r f).totalDegree ≤ r ∧
        ∀ m : σ →₀ ℕ,
          (clearMarked c r f).coeff m = f.coeff m * (c : ℤ)^(r - m.sum (fun _ n => n)) ∧
          ((clearMarked c r f).coeff m ≠ 0 ↔ f.coeff m ≠ 0) ∧
          |(clearMarked c r f).coeff m| ≤ |f.coeff m| * (c : ℤ)^r := by
  obtain ⟨c,hc,hd⟩ := Q484.Mixed.n15Mark mark disk localChoice
  refine ⟨c,hc,hd,?_⟩
  intro r f hf hr
  obtain ⟨hs,hn,he,hle⟩ := clearMarked_preserves hc f hf hr
  refine ⟨hs,hn,he,hle,?_⟩
  intro m
  refine ⟨clearMarked_coeff c r f m, ?_, ?_⟩
  · rw [← mem_support_iff, ← mem_support_iff, hs]
  · rw [clearMarked_coeff, abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg c)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1 : ℤ) ≤ c by exact_mod_cast hc) (Nat.sub_le _ _))
      (abs_nonneg _)

#print axioms clearMarkedActual
end Q484.N15
