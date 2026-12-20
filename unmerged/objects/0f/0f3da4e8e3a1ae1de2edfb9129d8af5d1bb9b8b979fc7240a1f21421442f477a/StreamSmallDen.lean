import Q484.Smooth.Ideal
namespace Q484.SingleCrystal
open NumberField NumberField.InfinitePlace Module Q484.Smooth
open scoped nonZeroDivisors Classical
set_option maxHeartbeats 1600000

theorem streamSmallDen {F : Type} [Field F] [NumberField F]
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥) :
    ∃ den : 𝓞 F, den ≠ 0 ∧ den ∈ G ∧
      (∑ τ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖τ (algebraMap (𝓞 F) F den)‖) ≤
        Real.logb 2 (Ideal.absNorm G : ℝ) + (finrank ℚ F : ℝ) +
          Real.logb 2 |(NumberField.discr F : ℝ)| := by
  let J : (Ideal (𝓞 F))⁰ := ⟨G,mem_nonZeroDivisors_iff_ne_zero.mpr hG⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, hne, hb⟩ :=
    exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr F (FractionalIdeal.mk0 F J)
  rw [Algebra.linearMap_apply] at hne hb
  refine ⟨a,fun he => hne (by rw [he,map_zero]),ha,?_⟩
  rw [FractionalIdeal.coe_mk0,FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast] at hb
  have hd : 1 ≤ |(NumberField.discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  have hn : 0 < finrank ℚ F := Module.finrank_pos
  have hfac : ((finrank ℚ F).factorial : ℝ) ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F := by
    exact_mod_cast Nat.factorial_le_pow (finrank ℚ F)
  have hcx : (4 / Real.pi) ^ nrComplexPlaces F ≤ (2:ℝ)^finrank ℚ F := by
    have h := card_add_two_mul_card_eq_rank F
    exact (pow_le_pow_left₀ (by positivity) (show 4 / Real.pi ≤ 2 by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hp : (0:ℝ) < Ideal.absNorm G := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)
  have hnorm : |(Algebra.norm ℚ (algebraMap (𝓞 F) F a) : ℝ)| ≤
      (Ideal.absNorm G : ℝ) * 2^finrank ℚ F * |(NumberField.discr F : ℝ)| := by
    refine hb.trans (mul_le_mul ?_ (Real.sqrt_le_self_iff.mpr (Or.inr hd)) (by positivity) (by positivity))
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcx hp.le) hfac (by positivity) (by positivity)
  have prod : ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ =
      |(Algebra.norm ℚ (algebraMap (𝓞 F) F a) : ℝ)| := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, ← Real.norm_eq_abs]
    simp
    exact (Real.norm_eq_abs _).symm.trans (Rat.norm_cast_real _)
  have hnz (τ : F →ₐ[ℚ] ℂ) : ‖τ (algebraMap (𝓞 F) F a)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero τ).mpr hne)
  rw [← prod] at hnorm
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Finset.prod_pos fun τ _ => lt_of_le_of_ne (norm_nonneg _) (hnz τ).symm) hnorm
  rw [Real.logb_mul (by positivity) (by linarith),Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow,show Real.logb 2 2 = 1 by rw [Real.logb,div_self (Real.log_pos (by norm_num)).ne'],mul_one] at h
  simpa only [Real.logb,Real.log_prod (fun τ _ => hnz τ),Finset.sum_div] using h
#print axioms streamSmallDen
end Q484.SingleCrystal
