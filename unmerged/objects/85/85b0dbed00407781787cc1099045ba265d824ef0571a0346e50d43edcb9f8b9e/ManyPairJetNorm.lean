import Q484.HeightFull.ChosenPsiNorm
namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Readout Q484.Smooth NumberField
variable {F : Type} [Field F] [NumberField F]

theorem manyPairJetIdealNorm {I B H : Ideal (𝓞 F)} (D e J : ℕ)
    (hi : I ≠ ⊥) (hb : B ≠ ⊥) (hh : H ≠ ⊥)
    {P G R : ℝ} (hI : normalizedLogNorm I ≤ P)
    (hB : normalizedLogNorm B ≤ G) (hH : normalizedLogNorm H ≤ R) :
    let L := I * H^D * (B * H^e)^J * factorialIdeal J
    L ≠ ⊥ ∧ normalizedLogNorm L ≤ P + (D + (e:ℝ) * J) * R + J * G + J * Real.log J := by
  have h := chosenPsiNorm D e J 0 hi hb hh hh hH hH
  simp only [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero] at h
  have hf : Real.log (J.factorial : ℝ) ≤ J * Real.log J := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos J)
      (by exact_mod_cast Nat.factorial_le_pow J)
  refine ⟨h.1,h.2.trans ?_⟩
  linarith only [hI,mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) J),hf]

#print axioms manyPairJetIdealNorm
end Q484.JointCrystal

