import Q484.Quant.Eval
import Q484.Quant.Norm

namespace Q484.Quant
open MvPolynomial Finset

/-- The bound is chosen before the integral polynomial and the distinguished embedding. -/
theorem u11_other_factors {ι K L : Type*} [Fintype ι] [Field K] [CharZero K]
    [NormedField L] [CharZero L] [IsUltrametricDist L]
    (l : ι → L) (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (f : MvPolynomial ι K), f.totalDegree ≤ r →
      (∀ m, IsIntegral ℤ (f.coeff m)) →
      ∀ (s : Finset (K →ₐ[ℚ] L)) (τ : K →ₐ[ℚ] L), τ ∈ s →
        ‖eval l (∏ σ ∈ s, MvPolynomial.map σ.toRingHom f)‖ ≤
          ‖eval l (MvPolynomial.map τ.toRingHom f)‖ * B ^ (s.card - 1) := by
  classical
  obtain ⟨B, hb, bound⟩ := integral_eval_bound l r
  refine ⟨B, hb, ?_⟩
  intro f hd hi s τ ht
  rw [map_prod, ← Finset.mul_prod_erase s _ ht, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _σ ∈ s.erase τ, B := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro σ _
      apply bound
      · rwa [normDegree_map]
      · intro m
        rw [coeff_map]
        exact map_isIntegral_int σ.toRingHom (hi m)
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem ht]
end Q484.Quant
