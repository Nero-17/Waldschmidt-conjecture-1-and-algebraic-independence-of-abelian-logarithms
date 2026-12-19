import Q484.HeightFull.Rank61SingleBounds
import Q484.HeightFull.SameCurveAugment
import Q484.HeightFull.ChosenGridOrigin

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Filter
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

def rank61SingleCoeffs (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (F : Type) [Field F] [CharZero F]
    (j : Fin (2*r) → SingleCol I J) : MvPolynomial (MarkParam I J) F :=
  ∑ w : Word I J r with collapseCol ∘ w = j, coefficients row col r f a F w

theorem rank61SinglePair (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) {F : Type} [Field F] [CharZero F]
    (φ : MvPolynomial (MarkParam I J) F →+* ℂ)
    (y : (Fin (2*r) → SingleCol I J) → ℂ) :
    (∑ j, φ (rank61SingleCoeffs row col r f a F j) * y j) =
      ∑ w : Word I J r, φ (coefficients row col r f a F w) * diagonalTensor ℂ (2*r) y w := by
  rw [← Finset.sum_fiberwise Finset.univ (fun w : Word I J r => collapseCol ∘ w)
    (fun w => φ (coefficients row col r f a F w) * diagonalTensor ℂ (2*r) y w)]
  apply Finset.sum_congr rfl
  intro j _
  rw [rank61SingleCoeffs, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  change _ = _ * y (collapseCol ∘ w)
  rw [(Finset.mem_filter.mp hw).2]

theorem rank61SingleOrigin (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (D : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {F : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ) (L : ℕ),
    1 ≤ L → L ≤ m^D → ∀ (x : MarkParam I J → Fin L) (j : Fin (2*r) → SingleCol I J),
    ‖σ (eval (fun i => gridNode F (x i)) (rank61SingleCoeffs row col r f a F j))‖ ≤
      (m:ℝ)^(1+D*fixedDegree row col r f a+1) := by
  filter_upwards [chosenGridOrigin row col r f a D, eventually_ge_atTop (Fintype.card (Word I J r))]
    with m h hm
  intro F _ _ σ L hL hD x j
  rw [rank61SingleCoeffs, map_sum, map_sum, pow_succ, mul_comm _ (m : ℝ)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun w _ => h σ L hL hD x w)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_univ _).trans hm

open Matrix
set_option maxHeartbeats 1600000
theorem rank61SinglePower {d : ℕ} (e : Fin d ≃ SingleCol I J) (row col : J → I)
    (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (D : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → L ≤ m^D →
    ∀ (x : MarkParam I J → Fin L) (n : ℂ) (hn : n ≠ 0),
    let M := ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)).submatrix e e)ᵀ
    ∀ {F : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ),
    ∃ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 ∧
      (∀ j : Fin (2*r) → Fin d, ‖σ (eval (fun i => gridNode F (x i))
        (rank61SingleCoeffs row col r f a F (e ∘ j)))‖ ≤ (m:ℝ)^b) ∧
      (∀ i j, ‖M i j‖ ≤ (m:ℝ)^b) ∧ (∀ i j, ‖V i j‖ ≤ (m:ℝ)^b) := by
  obtain ⟨b,hb⟩ := rank61SingleBounds e row col a D Ω U hτ hU
  refine ⟨max b (1+D*fixedDegree row col r f a+1), ?_⟩
  filter_upwards [hb, rank61SingleOrigin row col r f a D, eventually_ge_atTop 1] with m hm hv h1
  intro L hl hL x n hn M F _ _ σ
  obtain ⟨V,he,hM,hV⟩ := hm L hl hL x n hn
  have h1' : (1:ℝ) ≤ m := by exact_mod_cast h1
  exact ⟨V,he,fun j => (hv σ L hl hL x (e ∘ j)).trans (pow_le_pow_right₀ h1' (le_max_right _ _)),
    fun i j => (hM i j).trans (pow_le_pow_right₀ h1' (le_max_left _ _)),
    fun i j => (hV i j).trans (pow_le_pow_right₀ h1' (le_max_left _ _))⟩
#print axioms rank61SinglePower

#print axioms rank61SinglePair
#print axioms rank61SingleOrigin
end
end Q484.HeightGrid
