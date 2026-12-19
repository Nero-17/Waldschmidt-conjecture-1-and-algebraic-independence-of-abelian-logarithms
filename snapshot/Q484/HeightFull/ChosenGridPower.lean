import Q484.HeightFull.ChosenGridMatrix
import Q484.HeightFull.ChosenGridOrigin
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Filter Matrix
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
set_option maxHeartbeats 1600000
theorem chosenGridPower {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I)
    (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (D : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → L ≤ m^D →
    ∀ (x : MarkParam I J → Fin L) (n : ℂ) (hn : n ≠ 0),
    let M := ((markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ).submatrix e e)ᵀ
    ∀ {F : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ),
    ∃ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 ∧
      (∀ j : Fin (2*r) → Fin d, ‖σ (eval (fun i => gridNode F (x i))
        (coefficients row col r f a F (e ∘ j)))‖ ≤ (m:ℝ)^b) ∧
      (∀ i j, ‖M i j‖ ≤ (m:ℝ)^b) ∧ (∀ i j, ‖V i j‖ ≤ (m:ℝ)^b) := by
  obtain ⟨b,hb⟩ := chosenGridMatrix e row col a D Ω U hτ hU
  refine ⟨max b (1+D*fixedDegree row col r f a), ?_⟩
  filter_upwards [hb, chosenGridOrigin row col r f a D, eventually_ge_atTop 1] with m hm hv h1
  intro L hl hL x n hn M F _ _ σ
  obtain ⟨V,he,hM,hV⟩ := hm L hl hL x n hn
  have h1' : (1:ℝ) ≤ m := by exact_mod_cast h1
  exact ⟨V,he,fun j => (hv σ L hl hL x (e ∘ j)).trans (pow_le_pow_right₀ h1' (le_max_right _ _)),
    fun i j => (hM i j).trans (pow_le_pow_right₀ h1' (le_max_left _ _)),
    fun i j => (hV i j).trans (pow_le_pow_right₀ h1' (le_max_left _ _))⟩
#print axioms chosenGridPower
end Q484.HeightGrid
