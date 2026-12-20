import Q484.HeightFull.ChosenMeasuredStream
import Q484.HeightGrid.ArchMass
import Q484.SingleCrystal.DyadicWaveData
namespace Q484.SingleCrystal
open Q484.HeightGrid Q484.Tensor NumberField MvPolynomial Q484.Division
open scoped Classical
variable {F V X Z : Type} [Field F] [NumberField F] [Fintype X]
    (s : Finset (Ideal (𝓞 F)))
    (P : ↥s → Z → Matrix X X (MvPolynomial V F))

noncomputable def streamLetters (v : Ideal (𝓞 F)) : Z → Matrix X X (MvPolynomial V F) :=
  if h : v ∈ s then P ⟨v,h⟩ else 0

theorem streamLetters_apply (v : ↥s) : streamLetters s P v.val = P v := by
  simp [streamLetters,v.property]

theorem streamLetters_mass {deg : ℕ} {mass : ℝ}
    (hd : ∀ v l i j, (P v l i j).totalDegree ≤ deg)
    (ha : ∀ v (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (P v l i j) ≤ mass) :
    ∀ v ∈ s, ∀ l i j, (streamLetters s P v l i j).totalDegree ≤ deg ∧
      ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ (streamLetters s P v l i j).support,
        ‖τ ((streamLetters s P v l i j).coeff e)‖ ≤ mass := by
  intro v hv l i j
  rw [show streamLetters s P v = P ⟨v,hv⟩ from streamLetters_apply s P ⟨v,hv⟩]
  refine ⟨hd _ _ _ _, fun τ => ?_⟩
  have b : nodeMass τ 1 (P ⟨v,hv⟩ l i j) ≤ mass :=
    le_trans (Finset.single_le_sum (f := fun r => nodeMass τ 1 (P ⟨v,hv⟩ l i r))
      (fun r _ => nodeMass_pos₀ _ _ _) (Finset.mem_univ j)) (ha _ τ l i)
  simpa [nodeMass] using b

theorem streamLetters_pair {K : ↥s → Type} [∀ v, NormedField (K v)]
    (σ : ∀ v, F →+* K v) (x : ∀ v, V → K v)
    (raw : Z → Matrix X X F) (M prec : ℝ) (bits : ℕ)
    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (σ v (raw l i j))
      (eval (x v) (MvPolynomial.map (σ v) (P v l i j)))) :
    let B := max ((2:ℝ)^bits) ((2:ℝ)^M)
    (2:ℝ)^bits ≤ B ∧ (∀ v l i j, ‖σ v (raw l i j)‖ ≤ B) ∧
      ∀ v l i j, localPair B ((2:ℝ)^(-40*prec)) (σ v (raw l i j))
        (eval (x v) (MvPolynomial.map (σ v) (streamLetters s P v.val l i j))) := by
  refine ⟨le_max_left _ _,fun v l i j => (pair v l i j).1.trans (le_max_right _ _),?_⟩
  intro v l i j
  rw [streamLetters_apply]
  exact ⟨(pair v l i j).1.trans (le_max_right _ _),
    (pair v l i j).2.1.trans (le_max_right _ _),(pair v l i j).2.2⟩

#print axioms streamLetters_mass
#print axioms streamLetters_pair
end Q484.SingleCrystal
