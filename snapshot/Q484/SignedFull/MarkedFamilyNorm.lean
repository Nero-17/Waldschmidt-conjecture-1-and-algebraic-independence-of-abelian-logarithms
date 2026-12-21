import Q484.SignedFull.MarkedFamilyIdeal
namespace Q484.HeightGrid
open NumberField Module Q484.Smooth
variable {F : Type} [Field F] [NumberField F]

private theorem cm_norm_mul (G H : Ideal (𝓞 F)) (hg : G ≠ ⊥) (hh : H ≠ ⊥) :
    normalizedLogNorm (G * H) = normalizedLogNorm G + normalizedLogNorm H := by
  unfold normalizedLogNorm
  rw [map_mul,Nat.cast_mul,Real.log_mul,add_div]
  · exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hg)
  · exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hh)

theorem cm_norm_budget (G : Ideal (𝓞 F)) (hg : G ≠ ⊥) {n b : ℕ}
    (hn : 0 < n) (hb : 0 < b) {S : ℝ} (h : normalizedLogNorm G ≤ S) :
    let H := G * Ideal.span {(n : 𝓞 F)} * Ideal.span {(b : 𝓞 F)}
    H ≠ ⊥ ∧ Real.logb 2 (Ideal.absNorm H : ℝ) / (finrank ℚ F : ℝ) ≤
      S / Real.log 2 + Real.logb 2 ((n*b : ℕ) : ℝ) := by
  intro H
  have h₁ := natCast_span_ne_bot (K := F) hn
  have h₂ := natCast_span_ne_bot (K := F) hb
  have h₃ := mul_ne_zero hg h₁
  refine ⟨mul_ne_zero h₃ h₂,?_⟩
  have he : normalizedLogNorm H ≤ S + (Real.log (n : ℝ) + Real.log (b : ℝ)) := by
    unfold H
    rw [cm_norm_mul _ _ h₃ h₂,cm_norm_mul _ _ hg h₁,normalizedLogNorm_natCast,
      normalizedLogNorm_natCast,add_assoc]
    exact add_le_add h le_rfl
  rw [Real.logb,div_right_comm]
  change normalizedLogNorm H / Real.log 2 ≤ _
  rw [Real.logb,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← add_div]
  exact div_le_div_of_nonneg_right he (Real.log_pos (by norm_num)).le
end Q484.HeightGrid
