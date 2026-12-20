import Q484.HeightFull.Rank61SingleBounds
import Q484.FourierCut.GridPhysical
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Filter Matrix Q484.FourierCut
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem singleStageDirection83 {d : ℕ} (e : Fin d ≃ SingleCol I J) (row col : J → I)
    (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) :
    ∃ A : ℕ, ∀ᶠ m : ℕ in atTop, 1 ≤ (m:ℝ)^A ∧ 2*Real.pi ≤ (m:ℝ)^A ∧
    ∀ L : ℕ, 1 ≤ L → L ≤ m^depth → ∀ (x : MarkParam I J → Fin L) (n : ℂ) (hn : n ≠ 0),
    let M := (2 * Real.pi * Complex.I : ℂ) •
      ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)).submatrix e e)ᵀ
    ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ (m:ℝ)^A := by
  obtain ⟨b,hb⟩ := rank61SingleBounds e row col a depth Ω U hτ hU
  refine ⟨b+1,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (max (2*Real.pi) ((d:ℝ)*(2*Real.pi))))] with m hm hm1 hmax
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  refine ⟨one_le_pow₀ h1, ((le_max_left _ _).trans hmax).trans (le_self_pow₀ h1 (by omega)),?_⟩
  intro L hl hL x n hn M i
  obtain ⟨_,_,hM,_⟩ := hm L hl hL x n hn
  have hnz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hd (j : Fin d) : ‖symbolDirections M i j‖ ≤ (m:ℝ)^b := by
    rw [symbolDirections]
    simp only [M,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hnz]
    exact hM i j
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun j _ => hd j))
    (by positivity : 0 ≤ 2*Real.pi)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ,
    mul_comm (d:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hmax) (by positivity)
#print axioms singleStageDirection83
end Q484.HeightGrid

