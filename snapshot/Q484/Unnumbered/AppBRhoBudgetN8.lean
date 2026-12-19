import Q484.Unnumbered.AppBUniformPriceN7
import Q484.Unnumbered.AppBMergeErrorsN7

namespace Q484.Unnumbered
open Q484.Spectral Real

theorem appBRhoBudgetN8 {ι : Type} [Fintype ι] {E b : ℕ} {U : ℝ}
    (hE : 0 < E) (hu : 2 ≤ U)
    (Y B Z : ι → ℝ) (hy : 1 ≤ frob Y)
    (hc : (Fintype.card ι : ℝ) ≤ (2 : ℝ)^(2*E))
    (hs : 12 * U^101 ≤ (2 : ℝ)^(19*E))
    (hb : 4 * (b : ℝ) * U^101 ≤ ((20*E : ℕ) : ℝ))
    (first : ∀ i, ∃ a : ℤ, |Y i - B i - (2 : ℝ)^(20*E) * a| ≤ (2 : ℝ)^(-(21*(E : ℤ))))
    (second : ∀ i, ∃ a : ℤ, |B i - Z i - (2 : ℝ)^(20*E) * a| ≤ (2 : ℝ)^(-(21*(E : ℤ)))) :
    ∃ G : ι → ℝ, (∀ i, ∃ a : ℤ, G i = (2 : ℝ)^(20*E) * a) ∧
      frob (Y-Z-G) / frob Y * U^101 ≤ 1 / 12 ∧
      (log (1 + 3*(frob (Y-Z-G) / frob Y)) / log 2 +
        (b : ℝ) / ((b : ℝ) + ((20*E : ℕ) : ℝ))) * U^101 ≤ 1 := by
  choose a ha using fun i => appBMergeErrorsN7 hE (first i) (second i)
  let G := fun i => (2 : ℝ)^(20*E) * (a i : ℝ)
  have hpow : 0 < U := by linarith
  have he : frob (Y-Z-G) ≤ ((2 : ℝ)^(19*E))⁻¹ := by
    unfold frob
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _i : ι, (((2 : ℝ)^(20*E))⁻¹)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi : |(Y-Z-G) i| ≤ ((2 : ℝ)^(20*E))⁻¹ := by
          have h := ha i
          rw [zpow_neg, show 20 * (E : ℤ) = ((20*E : ℕ) : ℤ) by omega,
            zpow_natCast] at h
          exact h
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (Fintype.card ι : ℝ) * (((2 : ℝ)^(20*E))⁻¹)^2 := by simp
      _ ≤ (2 : ℝ)^(2*E) * (((2 : ℝ)^(20*E))⁻¹)^2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = (((2 : ℝ)^(19*E))⁻¹)^2 := by
        rw [show 20*E = E + 19*E by omega, pow_add, Nat.mul_comm 2 E, pow_mul]
        field_simp
  have hf : 0 ≤ frob (Y-Z-G) := sqrt_nonneg _
  have hsmall : frob (Y-Z-G) / frob Y * U^101 ≤ 1 / 12 := by
    refine (mul_le_mul_of_nonneg_right ((div_le_self hf hy).trans he)
      (by positivity : 0 ≤ U^101)).trans ?_
    rw [inv_mul_eq_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    linarith
  exact ⟨G, fun i => ⟨a i, rfl⟩, hsmall,
    appBRhoBoundN7 hu (div_nonneg hf (by linarith)) (by omega : 0 < 20*E) hsmall hb⟩

#print axioms appBRhoBudgetN8
end Q484.Unnumbered
