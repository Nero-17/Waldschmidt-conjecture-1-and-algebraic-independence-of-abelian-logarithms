import Q484.HeightFull.ChosenGridSum
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Filter Matrix
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
set_option maxHeartbeats 1600000
theorem chosenGridMatrix {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I)
    (a : MarkIndex I J → ℤ) (D : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → L ≤ m^D →
    ∀ (x : MarkParam I J → Fin L) (n : ℂ) (hn : n ≠ 0),
    let M := ((markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ).submatrix e e)ᵀ
    ∃ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 ∧
      (∀ i j, ‖M i j‖ ≤ (m:ℝ)^b) ∧ (∀ i j, ‖V i j‖ ≤ (m:ℝ)^b) := by
  let T := samplePeriodMatrix I J U
  let A := shearPoly row col
  obtain ⟨b,hb⟩ := chosenGridSum (fun (_ : Col I J) j k => A k j)
    (fun i _ k => U.det⁻¹ * T i k) a D
  obtain ⟨c,hc⟩ := chosenGridSum (fun i (_ : Col I J) k => A.adjugate i k)
    (fun _ j k => U.det * T⁻¹ k j) a D
  refine ⟨max b c, ?_⟩
  filter_upwards [hb,hc,eventually_ge_atTop 1] with m hm hv h1
  intro L hl hL x n hn M
  let z := fullPoint a (some x)
  let B := markedIncrementMatrix row col z n hn Ω U hτ
  have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (markedIncrementMatrix_unit row col z n hn Ω U hτ)
  have h1' : (1:ℝ) ≤ m := by exact_mod_cast h1
  refine ⟨((B⁻¹).submatrix e e)ᵀ, ?_, ?_, ?_⟩
  · ext i j
    change (((B⁻¹).submatrix e e)ᵀ * (B.submatrix e e)ᵀ) i j = _
    rw [← Matrix.transpose_mul, Matrix.transpose_apply, Matrix.mul_apply]
    have h := Equiv.sum_comp e (fun k => B (e j) k * B⁻¹ k (e i))
    simp only [Matrix.submatrix_apply]
    rw [h, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu]
    simp [Matrix.one_apply,eq_comm]
  · intro i j
    change ‖B (e j) (e i)‖ ≤ _
    have he : B = U.det⁻¹ • (T * shearMatrix row col z) := by
      rw [show T * shearMatrix row col z = U.det • B from
        (markedIncrementMatrix_eq row col z n hn Ω U hτ hU).symm, inv_smul_smul₀ hτ]
    rw [he, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum,
      ← shearPoly_eval row col z]
    simp only [Matrix.map_apply, ← mul_assoc]
    exact (hm L hl hL x (e j) (e i)).trans (pow_le_pow_right₀ h1' (le_max_left _ _))
  · intro i j
    change ‖B⁻¹ (e j) (e i)‖ ≤ _
    have hadj : A.adjugate.map (aeval z) = (shearMatrix row col z).adjugate :=
      ((aeval z : MvPolynomial (MarkParam I J) ℚ →ₐ[ℚ] ℂ).map_adjugate
        A).trans (congrArg Matrix.adjugate (shearPoly_eval row col z))
    have he : B⁻¹ = U.det • ((shearMatrix row col z).adjugate * T⁻¹) := by
      rw [show (shearMatrix row col z).adjugate * T⁻¹ = U.det⁻¹ • B⁻¹ from
        (inverse_shear row col n hn Ω U hτ hU z).symm, smul_inv_smul₀ hτ]
    rw [he, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, ← hadj]
    refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl ?_)))
      ((hv L hl hL x (e j) (e i)).trans (pow_le_pow_right₀ h1' (le_max_right _ _)))
    intro k _
    simp only [Matrix.map_apply,z]
    ring
#print axioms chosenGridMatrix
end Q484.HeightGrid
