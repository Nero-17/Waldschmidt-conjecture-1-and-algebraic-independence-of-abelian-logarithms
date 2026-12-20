import Q484.SingleCrystal.StreamSmallDen
namespace Q484.SingleCrystal
open NumberField Module Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2000000

theorem streamReceivePrice {Base F : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    (bits p steps t q : ℕ) (M P : ℝ) (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (hq : (q:ℝ) ≤ P)
    (hB : ((bits:ℝ) + max (bits:ℝ) M * (p+1)) * (steps+2) * (1+t) ≤ 28*P)
    (hgain : Real.logb 2 (finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| / (finrank ℚ F:ℝ) +
      2*q + (t:ℝ)*((Real.logb 2 (Ideal.absNorm G:ℝ)+(finrank ℚ F:ℝ)+Real.logb 2 |(NumberField.discr F:ℝ)|)/(finrank ℚ F:ℝ)) ≤
      (P/Real.logb 2 prime -1)*Real.logb 2 (Ideal.absNorm place:ℝ)/(finrank ℚ Base:ℝ)) :
    let B := ((2:ℝ)^bits * (max ((2:ℝ)^bits) ((2:ℝ)^M))^(p+1))^(steps+2)
    (2:ℝ)^P * (B * B ^ t) ≤ (2:ℝ)^(29*P) ∧ 29*P + q ≤ 30*P ∧
    ∃ den : 𝓞 F, den ≠ 0 ∧
      (∀ x : F, IdealClears G x → IsIntegral ℤ (algebraMap (𝓞 F) F den * x)) ∧
      Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) + q -
      (P / Real.logb 2 prime - 1) * Real.logb 2 (Ideal.absNorm place : ℝ) / (finrank ℚ Base : ℝ) +
      (t : ℝ) * (∑ τ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖τ (algebraMap (𝓞 F) F den)‖) /
        (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ) := by
  intro B
  obtain ⟨den,hn,hm,hs⟩ := streamSmallDen G hG
  refine ⟨?_,by linarith,den,hn,?_,?_⟩
  · have hmax : max ((2:ℝ)^bits) ((2:ℝ)^M) = (2:ℝ)^(max (bits:ℝ) M) := by
      rw [← Real.rpow_natCast]
      rcases le_total (bits:ℝ) M with h|h
      · rw [max_eq_right h,max_eq_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) h)]
      · rw [max_eq_left h,max_eq_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) h)]
    have hb : B = (2:ℝ)^(((bits:ℝ) + max (bits:ℝ) M * (p+1)) * (steps+2)) := by
      unfold B
      rw [hmax,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) bits,
        ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      push_cast <;> rfl
    rw [hb,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ)<2),
      ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  · intro x hx
    obtain ⟨a,ha⟩ := hx den hm
    rw [ha]
    exact a.property
  · rw [mul_div_assoc (t:ℝ)]
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs
      (Nat.cast_nonneg (finrank ℚ F))) (Nat.cast_nonneg (α:=ℝ) t)
    linarith
#print axioms streamReceivePrice
end Q484.SingleCrystal
