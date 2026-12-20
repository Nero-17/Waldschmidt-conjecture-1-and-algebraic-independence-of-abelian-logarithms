import Q484.HeightFull.ChosenSignedFixedField
import Q484.SignedFull.DirectFinalJetMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Smooth MvPolynomial
open scoped Classical
set_option maxHeartbeats 1400000
variable {I J F : Type} [Field F] [CharZero F] [DecidableEq (Col I J)] {n : ℕ}
    (σ : F →ₐ[ℚ] ℂ)

private theorem fixedBranchMass {V : Type} (a a' : V) (P Q : MvPolynomial V F)
    (b : Fin 3) (z : F) {H B : ℝ} (hb : 0 ≤ B) (hs : ‖σ z‖ ≤ B)
    (hp : nodeMass σ 1 P ≤ H) (hq : nodeMass σ 1 Q ≤ H) :
    nodeMass σ 1 (if b = 0 then X a' * P else if b = 1 then (C (6:F)*X a^2-C z)*P else X a*P+Q)
      ≤ (6+B)*H := by
  let μ := fun p : MvPolynomial V F => nodeMass σ 1 p
  have hH := (nodeMass_pos₀ _ _ _).trans hp
  have mul {p q : MvPolynomial V F} {a b : ℝ}
      (hp : μ p ≤ a) (hq : μ q ≤ b) : μ (p*q) ≤ a*b :=
    (gridNodeMul σ _ _).trans (mul_le_mul hp hq (nodeMass_pos₀ _ _ _) ((nodeMass_pos₀ _ _ _).trans hp))
  have sub {p q : MvPolynomial V F} {a b : ℝ}
      (hp : μ p ≤ a) (hq : μ q ≤ b) : μ (p-q) ≤ a+b := by
    simp only [μ, gridNodeSimplex, map_sub] at *
    exact (simplexMass_sub _ _).trans (add_le_add hp hq)
  have add {p q : MvPolynomial V F} {a b : ℝ}
      (hp : μ p ≤ a) (hq : μ q ≤ b) : μ (p+q) ≤ a+b := by
    simp only [μ, gridNodeSimplex, map_add] at *
    exact (simplexMass_add _ _).trans (add_le_add hp hq)

  have hv (v : V) : μ (X v) ≤ 1 := by
    rw [show μ (X v) = _ from gridNodeSimplex σ _,map_X]
    exact simplexMass_X _
  split
  · exact (mul (hv _) hp).trans (mul_le_mul_of_nonneg_right (by linarith) hH)
  split
  · rw [pow_two]
    have h6 : μ (C (6:F)) ≤ 6 := (gridNodeConst σ (6:F)).trans (by rw [map_ofNat]; norm_num)
    exact (mul (sub (mul h6 (mul (hv _) (hv _))) ((gridNodeConst σ z).trans hs)) hp).trans (by simp)
  · exact (add (mul (hv _) hp) hq).trans (by nlinarith)

theorem finalJetFixedField_mass_sharp (re : Fin n ≃ Col I J) (c : Fin 2 → F)
    {B : ℝ} (hc : ∀ j, ‖σ (c j)‖ ≤ B) (t : Fin n) (x : Fin 2 × Fin 3) :
    nodeMass σ 1 (finalJetFixedField re c t x) ≤ 6+B := by
  rcases x with ⟨j,b⟩
  have hb := (norm_nonneg _).trans (hc j)
  have hv (a : Fin 2) : nodeMass σ 1 (C (finalJetFixedAxis F re j t a) : MvPolynomial (Fin 2 × Fin 3) F) ≤ 1 := by
    refine (gridNodeConst σ _).trans ?_
    by_cases h : Col.fixed a j = re t <;> simp [finalJetFixedAxis, Pi.single_apply, h]
  exact (fixedBranchMass σ (j,0) (j,1) _ _ b (c j) hb (hc j) (hv 0) (hv 1)).trans (by linarith)

theorem finalJetFixedField_mass (re : Fin n ≃ Col I J) (c : Fin 2 → F)
    {B : ℝ} (hc : ∀ j, ‖σ (c j)‖ ≤ B) (t : Fin n) (x : Fin 2 × Fin 3) :
    nodeMass σ 1 (finalJetFixedField re c t x) ≤ 7+B :=
  (finalJetFixedField_mass_sharp σ re c hc t x).trans (by linarith)

#print axioms finalJetFixedField_mass
end Q484.Signed.Direct

