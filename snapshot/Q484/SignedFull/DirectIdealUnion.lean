import Q484.SignedFull.DirectGridIdeal
import Q484.Smooth.IdealNorm

namespace Q484.HeightGrid.Direct
open Q484.Smooth NumberField MvPolynomial
variable {F : Type} [Field F] [NumberField F] {D₁ D₂ : Ideal (𝓞 F)}

theorem directIdealUnionCost (h₁ : D₁ ≠ ⊥) (h₂ : D₂ ≠ ⊥) :
    normalizedLogNorm (D₁ * D₂) / Real.log 2 =
      normalizedLogNorm D₁ / Real.log 2 + normalizedLogNorm D₂ / Real.log 2 := by
  have ha := Nat.cast_ne_zero (R := ℝ) |>.mpr (mt Ideal.absNorm_eq_zero_iff.mp h₁)
  have hb := Nat.cast_ne_zero (R := ℝ) |>.mpr (mt Ideal.absNorm_eq_zero_iff.mp h₂)
  unfold normalizedLogNorm
  rw [map_mul, Nat.cast_mul, Real.log_mul ha hb, add_div, add_div]

theorem directIdealUnion {V S Index W Y B R : Type}
    (letters : V → S → Matrix Index Index (MvPolynomial R F))
    (wt : B → ℕ → F) (c : B → Matrix Index Index F) (T : Finset ℕ)
    (out : W → Matrix Y Index F) (input : Matrix Index Y F)
    (hletters : ∀ v t i j, gridIdealClear D₁ (letters v t i j))
    (hwc : ∀ t j, j ∈ T → IdealClears D₂ (wt t j))
    (hcc : ∀ t i j, IdealClears D₂ (c t i j))
    (ho : ∀ bb i j, IdealClears D₂ (out bb i j))
    (hiDen : ∀ i j, IdealClears D₂ (input i j))
    (h₁ : D₁ ≠ ⊥) (h₂ : D₂ ≠ ⊥) :
    let D := D₁ * D₂
    D ≠ ⊥ ∧
    normalizedLogNorm D / Real.log 2 =
      normalizedLogNorm D₁ / Real.log 2 + normalizedLogNorm D₂ / Real.log 2 ∧
    (∀ v t i j, gridIdealClear D (letters v t i j)) ∧
    (∀ t j, j ∈ T → IdealClears D (wt t j)) ∧
    (∀ t i j, IdealClears D (c t i j)) ∧
    (∀ bb i j, IdealClears D (out bb i j)) ∧
    (∀ i j, IdealClears D (input i j)) := by
  exact ⟨mul_ne_zero h₁ h₂, directIdealUnionCost h₁ h₂,
    fun v t i j => (hletters v t i j).restrict Ideal.mul_le_left,
    fun t j hj => (hwc t j hj).restrict Ideal.mul_le_right,
    fun t i j => (hcc t i j).restrict Ideal.mul_le_right,
    fun b i j => (ho b i j).restrict Ideal.mul_le_right,
    fun i j => (hiDen i j).restrict Ideal.mul_le_right⟩

#print axioms directIdealUnion
end Q484.HeightGrid.Direct
