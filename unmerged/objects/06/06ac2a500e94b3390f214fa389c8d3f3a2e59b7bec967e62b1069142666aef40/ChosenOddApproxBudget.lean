import Q484.HeightFull.ChosenOddApprox
namespace Q484.Local
open NumberField
variable {F : Type} [Field F] [NumberField F] {t : ℕ}

theorem chosenBase (p B : ℕ) [hp : Fact p.Prime] :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ℓ ≤ 3 ∧ ¬ p ∣ ℓ ∧
      B * Real.log 2 ≤ B * Real.log ℓ ∧ B * Real.log ℓ ≤ (2*B:ℝ) * Real.log 2 := by
  have h (ℓ : ℕ) (h₂ : 2 ≤ ℓ) (h₃ : ℓ ≤ 3) :
      B * Real.log 2 ≤ B * Real.log ℓ ∧ B * Real.log ℓ ≤ (2*B:ℝ) * Real.log 2 := by
    constructor
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast h₂)) (by positivity)
    · have he : (ℓ:ℝ) ≤ (2:ℝ)^2 := by exact_mod_cast (show ℓ ≤ 2^2 by omega)
      have hl : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
      have hm := Real.log_le_log hl he
      rw [Real.log_pow] at hm
      push_cast at hm
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg B)).trans_eq (by ring)
  by_cases he : p = 2
  · exact ⟨3, by decide, le_rfl, by rw [he]; decide, h 3 (by decide) le_rfl⟩
  · exact ⟨2, le_rfl, by decide, fun hd => he ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd),
      h 2 le_rfl (by decide)⟩

theorem chosenCommonBudget (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (fw : fullBallApproximation F)
    (r : Finset (FinitePlace F)) (badf : FinitePlace F → Finset (Fin t))
    (bada : InfinitePlace F → Finset (Fin t)) (Mf : FinitePlace F → ℝ)
    (Ma : InfinitePlace F → ℝ) (B c : ℕ) (C : ℝ)
    (hs : ∀ l ∉ r, badf l = ∅)
    (hr : ∀ (l : FinitePlace F), l ∉ r → l ((ℓ : F)^B) = 1)
    (hout : ∀ (l : FinitePlace F), l ∉ r → Mf l = 1)
    (hv : ∀ (l : FinitePlace F), l ∈ r → ∃ x : F, x ≠ 0 ∧ l x = Mf l)
    (ha : ∀ l, 0 < Ma l) (hf : ∀ l, 0 < Mf l)
    (hc : coefficientCost r (fun l => Real.log (Mf l)) (fun l => Real.log (Ma l)) ≤ C)
    (hb : ballThreshold F + C ≤ B * Real.log 2) :
    ∃ V : Matrix (Fin c) (Fin t) F,
      (∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (badf l) c h j - V h j) ≤
        (l ((ℓ : F) ^ B))⁻¹ / Mf l) ∧
      ∀ (l : InfinitePlace F) h j, ‖rowLagrange (rowNode ℂ) (bada l) c h j -
        l.embedding (V h j)‖ ≤ (Ma l)⁻¹ := by
  have budget := chosenRadiusBudget ℓ (by omega) r Mf Ma B C hf hr hc
    (hb.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hℓ)) (by positivity)))
  have h := chosenCommonApproximant (ℓ:ℤ) (by omega) fw r badf bada Mf Ma B c hs
    (fun l hl => by simp [hr l hl,hout l hl]) hv ha (by simpa using budget)
  simpa using h
#print axioms chosenCommonBudget
end Q484.Local
