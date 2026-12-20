import Q484.Smooth.IdealNorm
namespace Q484.SingleCrystal
open NumberField Module Q484.Smooth IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 2000000
theorem streamTotalGain {Base F : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    (prime : ℕ) [hp : Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    (bits steps t q : ℕ) (P logCost fieldCost : ℝ) (denom G : Ideal (𝓞 F))
    (hdenom : normalizedLogNorm denom ≤ logCost * Real.log 2)
    (norm : normalizedLogNorm G = 2 * (bits * Real.log 2) +
          (steps:ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm denom))
    (hfield : Real.logb 2 (finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| / (finrank ℚ F:ℝ) ≤ fieldCost)
    (precision : Real.logb 2 prime * (1 + (finrank ℚ Base:ℝ) * (fieldCost + 2*q +
      (t:ℝ)*(2*bits + (steps:ℝ)*(2*bits + logCost) + 1 + fieldCost))) ≤ P) :
    Real.logb 2 (finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| / (finrank ℚ F:ℝ) +
      2*q + (t:ℝ)*((Real.logb 2 (Ideal.absNorm G:ℝ)+(finrank ℚ F:ℝ)+Real.logb 2 |(NumberField.discr F:ℝ)|)/(finrank ℚ F:ℝ)) ≤
      (P/Real.logb 2 prime -1)*Real.logb 2 (Ideal.absNorm place:ℝ)/(finrank ℚ Base:ℝ) := by
  have htwo := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hd : 0 < (finrank ℚ F:ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hdB : 0 < (finrank ℚ Base:ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ Base)
  have hdisc : 1 ≤ |(NumberField.discr F:ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  have hfd : 0 ≤ Real.logb 2 (finrank ℚ F:ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ finrank ℚ F from Module.finrank_pos))) htwo.le
  have hdis : 0 ≤ Real.logb 2 |(NumberField.discr F:ℝ)| / (finrank ℚ F:ℝ) :=
    div_nonneg (div_nonneg (Real.log_nonneg hdisc) htwo.le) hd.le
  have hcost : 0 ≤ logCost := by
    have h : 0 ≤ normalizedLogNorm denom := by
      unfold normalizedLogNorm
      apply div_nonneg _ hd.le
      by_cases he : Ideal.absNorm denom = 0
      · simp [he]
      exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)
    exact nonneg_of_mul_nonneg_left (h.trans hdenom) htwo
  have hn : Real.logb 2 (Ideal.absNorm G:ℝ) / (finrank ℚ F:ℝ) ≤
      2*bits + (steps:ℝ)*(2*bits + logCost) := by
    rw [Real.logb,div_right_comm,div_le_iff₀ htwo]
    change normalizedLogNorm G ≤ _
    rw [norm]
    nlinarith only [mul_le_mul_of_nonneg_left hdenom (Nat.cast_nonneg (α:=ℝ) steps)]
  have hl : 1 ≤ Real.logb 2 (Ideal.absNorm place:ℝ) := by
    let v : HeightOneSpectrum (𝓞 Base) := ⟨place,inferInstance,NeZero.ne place⟩
    have h : (2:ℝ) ≤ Ideal.absNorm place := by
      exact_mod_cast (show 2 ≤ Ideal.absNorm place from HeightOneSpectrum.one_lt_absNorm v)
    rw [Real.logb,le_div_iff₀ htwo,one_mul]
    exact Real.log_le_log (by norm_num) h
  have hp' : 0 < Real.logb 2 prime :=
    div_pos (Real.log_pos (by exact_mod_cast hp.out.one_lt)) htwo
  have hfc := (add_nonneg hfd hdis).trans hfield
  rw [mul_comm,← le_div_iff₀ hp'] at precision
  have hpr : 0 ≤ P/Real.logb 2 prime - 1 := by
    apply sub_nonneg.mpr
    exact le_trans (le_add_of_nonneg_right (by positivity)) precision
  apply (le_div_iff₀ hdB).mpr
  refine le_trans ?_ (le_mul_of_one_le_right hpr hl)
  rw [mul_comm, add_div, add_div, div_self hd.ne']
  apply le_trans _ (le_sub_iff_add_le.mpr (by rw [add_comm]; exact precision))
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hfield _)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hn _) (by linarith)) (by positivity))) hdB.le
#print axioms streamTotalGain
end Q484.SingleCrystal
