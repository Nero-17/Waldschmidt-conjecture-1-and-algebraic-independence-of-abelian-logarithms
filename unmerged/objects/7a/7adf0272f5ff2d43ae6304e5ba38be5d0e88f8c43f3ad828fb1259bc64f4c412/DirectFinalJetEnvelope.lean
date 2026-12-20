import Q484.SignedFull.DirectFinalJetField
import Q484.SignedFull.DirectFinalJetMass
import Q484.Local.LiftEnvelope

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Local Q484.HeightGrid Q484.Smooth NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F : Type} [Field F] [NumberField F] [DecidableEq (Col I J₀)] {n : ℕ}
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)

private theorem jetFieldCoeff {V : Type} (a : V) (P Q : MvPolynomial V F)
    (b : Fin 3) (z : F) {D : Ideal (𝓞 F)} (hz : IdealClears D z)
    (hp : gridIdealClear ⊤ P) (hq : gridIdealClear ⊤ Q)
    (σ : F →ₐ[ℚ] ℂ) {H B : ℝ} (hb : 0 ≤ B) (hs : ‖σ z‖ ≤ B)
    (hP : ∀ m, ‖σ (P.coeff m)‖ ≤ H) (hQ : ∀ m, ‖σ (Q.coeff m)‖ ≤ H)
    (a' : V) (m : V →₀ ℕ) :
    let R := if b = 0 then X a' * P else if b = 1 then (C (6:F)*X a^2-C z)*P else X a*P+Q
    IdealClears D (R.coeff m) ∧ ‖σ (R.coeff m)‖ ≤ (6+B)*H := by
  have hH := (norm_nonneg _).trans (hP 0)
  have hX (x : V) (R : MvPolynomial V F) (hr : gridIdealClear ⊤ R)
      (h : ∀ i, ‖σ (R.coeff i)‖ ≤ H) :
      gridIdealClear ⊤ (X x * R) ∧ ∀ i, ‖σ ((X x * R).coeff i)‖ ≤ H := by
    constructor
    · intro i
      rw [coeff_X_mul']
      split
      · exact hr _
      · exact fun _ _ => ⟨0,by simp⟩
    · intro i
      rw [coeff_X_mul']
      split
      · exact h _
      · simpa using hH
  obtain ⟨h₁,h₂⟩ := hX a P hp hP
  intro R
  unfold R
  split
  · obtain ⟨h₃,h₄⟩ := hX a' P hp hP
    exact ⟨(h₃ m).restrict le_top,(h₄ m).trans (le_mul_of_one_le_left hH (by linarith))⟩
  split
  · obtain ⟨h₃,h₄⟩ := hX a _ h₁ h₂
    rw [sub_mul,pow_two,mul_assoc,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul]
    constructor
    · have h6 : IdealClears D (6:F) := fun d _ => ⟨d*6,by simp⟩
      have ha : IdealClears D ((6:F)*(X a*(X a*P)).coeff m) := by simpa using h6.mul (h₃ m)
      have hc : IdealClears D (z*P.coeff m) := by simpa using hz.mul (hp m)
      intro d hd
      obtain ⟨x,hx⟩ := ha d hd
      obtain ⟨y,hy⟩ := hc d hd
      exact ⟨x-y,by rw [mul_sub,hx,hy,map_sub]⟩
    · rw [map_sub,map_mul,map_mul,map_ofNat,add_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul (by norm_num) (h₄ _) (norm_nonneg _) (by norm_num))
        (mul_le_mul hs (hP _) (norm_nonneg _) hb)
  · rw [coeff_add,map_add]
    exact ⟨((h₁ m).add (hq m)).restrict le_top,(norm_add_le _ _).trans
      ((add_le_add (h₂ m) (hQ m)).trans (by nlinarith))⟩

end Q484.Signed.Direct
