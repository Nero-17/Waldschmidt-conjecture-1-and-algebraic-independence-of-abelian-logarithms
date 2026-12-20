import Q484.HeightFull.ChosenLocalIdeals
import Q484.Smooth.Principal

namespace Q484.HeightGrid
open Q484.Readout Q484.Smooth NumberField
open scoped NumberField
variable {F : Type} [Field F] [NumberField F]

private theorem chosenPsiMul {D L : Ideal (𝓞 F)} (hd : D ≠ ⊥) (hl : L ≠ ⊥) :
    normalizedLogNorm (D*L) = normalizedLogNorm D + normalizedLogNorm L := by
  unfold normalizedLogNorm
  rw [map_mul,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hd))
    (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hl)),add_div]

private theorem chosenPsiPow (D : Ideal (𝓞 F)) (n : ℕ) :
    normalizedLogNorm (D^n) = n * normalizedLogNorm D := by
  unfold normalizedLogNorm
  rw [map_pow,Nat.cast_pow,Real.log_pow,mul_div_assoc]

theorem chosenPsiNorm {Q U X Z : Ideal (𝓞 F)} (D E J cut : ℕ)
    (hq : Q ≠ ⊥) (hu : U ≠ ⊥) (hx : X ≠ ⊥) (hz : Z ≠ ⊥)
    {A B : ℝ} (ha : normalizedLogNorm X ≤ A) (hb : normalizedLogNorm Z ≤ B) :
    let L := Q * X^D * (U * X^E)^J * factorialIdeal J * Z^cut
    L ≠ ⊥ ∧ normalizedLogNorm L ≤ normalizedLogNorm Q + D*A +
      J*(normalizedLogNorm U + E*A) + Real.log (J.factorial:ℝ) + cut*B := by
  have hf : factorialIdeal (F:=F) J ≠ ⊥ := natCast_span_ne_bot (Nat.factorial_pos J)
  have h₀ := mul_ne_zero hq (pow_ne_zero D hx)
  have h₁ := mul_ne_zero hu (pow_ne_zero E hx)
  have h₂ := mul_ne_zero h₀ (pow_ne_zero J h₁)
  have h₃ := mul_ne_zero h₂ hf
  refine ⟨mul_ne_zero h₃ (pow_ne_zero cut hz), ?_⟩
  rw [chosenPsiMul h₃ (pow_ne_zero cut hz),chosenPsiMul h₂ hf,
    chosenPsiMul h₀ (pow_ne_zero J h₁),chosenPsiMul hq (pow_ne_zero D hx),
    chosenPsiPow,chosenPsiPow,chosenPsiPow,chosenPsiMul hu (pow_ne_zero E hx),
    chosenPsiPow, factorialIdeal, normalizedLogNorm_natCast]
  gcongr

#print axioms chosenPsiNorm
end Q484.HeightGrid
