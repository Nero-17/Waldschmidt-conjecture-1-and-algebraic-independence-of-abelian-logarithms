import Q484.HeightFull.Rank61SingleMatrix
import Q484.HeightFull.ChosenGridMatrix
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Filter Matrix
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
set_option maxHeartbeats 1600000

theorem singleMatrix_bound (M : Matrix (Col I J) (Col I J) ℂ) (m b : ℕ)
    (hc : Fintype.card (Col I J) ≤ m) (h : ∀ i j, ‖M i j‖ ≤ (m:ℝ)^b)
    (i j : SingleCol I J) : ‖singleMatrix M i j‖ ≤ (m:ℝ)^(b+1) := by
  rw [show singleMatrix M i j = (singleMatrix M *ᵥ Pi.single j 1) i by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply], singleMatrix_apply, Function.comp_apply,
    Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Col I J, (m:ℝ)^b := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : collapseCol k = j
      · simpa [Function.comp_apply,Pi.single_apply,hk] using h (selectCol i) k
      · simp [Function.comp_apply,Pi.single_apply,hk]
        <;> positivity
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

theorem rank61SingleBounds {d : ℕ} (e : Fin d ≃ SingleCol I J) (row col : J → I)
    (a : MarkIndex I J → ℤ) (D : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → L ≤ m^D →
    ∀ (x : MarkParam I J → Fin L) (n : ℂ) (hn : n ≠ 0),
    let M := ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)).submatrix e e)ᵀ
    ∃ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 ∧
      (∀ i j, ‖M i j‖ ≤ (m:ℝ)^b) ∧ (∀ i j, ‖V i j‖ ≤ (m:ℝ)^b) := by
  let f := (Fintype.equivFin (Col I J)).symm
  obtain ⟨b,hb⟩ := chosenGridMatrix f row col a D Ω U hτ hU
  refine ⟨b+1,?_⟩
  filter_upwards [hb,eventually_ge_atTop (Fintype.card (Col I J))] with m hm hc
  intro L hl hL x n hn M
  let z := fullPoint a (some x)
  let B := markedIncrementMatrix row col z n hn Ω U hτ
  have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (markedIncrementMatrix_unit row col z n hn Ω U hτ)
  obtain ⟨V,hV,hb₁,hb₂⟩ := hm L hl hL x n hn
  change V * (B.submatrix f f)ᵀ = 1 at hV
  have hi : (B.submatrix f f)ᵀ * ((B⁻¹).submatrix f f)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hu,
      Matrix.submatrix_one_equiv, Matrix.transpose_one]
  have he : V = ((B⁻¹).submatrix f f)ᵀ := by
    calc
      V = V * ((B.submatrix f f)ᵀ * ((B⁻¹).submatrix f f)ᵀ) := by rw [hi,mul_one]
      _ = _ := by rw [← mul_assoc,hV,one_mul]
  have bound (i j : Col I J) : ‖B i j‖ ≤ (m:ℝ)^b := by
    change ∀ i j, ‖B (f j) (f i)‖ ≤ (m:ℝ)^b at hb₁
    simpa only [Equiv.apply_symm_apply] using hb₁ (f.symm j) (f.symm i)
  have invbound (i j : Col I J) : ‖B⁻¹ i j‖ ≤ (m:ℝ)^b := by
    rw [he] at hb₂
    change ∀ i j, ‖B⁻¹ (f j) (f i)‖ ≤ (m:ℝ)^b at hb₂
    simpa only [Equiv.apply_symm_apply] using hb₂ (f.symm j) (f.symm i)
  have keep (y : SingleCol I J → ℂ) :
      (singleMatrix B *ᵥ y) ∘ collapseCol = B *ᵥ (y ∘ collapseCol) := by
    rw [singleMatrix_apply]
    unfold B markedIncrementMatrix
    rw [LinearMap.toMatrix'_mulVec]
    funext i
    cases i <;> rfl
  have prod : singleMatrix B⁻¹ * singleMatrix B = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, singleMatrix_apply B⁻¹, keep,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.one_mulVec]
    funext j
    simp only [Function.comp_apply,collapse_select]
  have prod' : singleMatrix B * singleMatrix B⁻¹ = 1 := mul_eq_one_comm.mp prod
  refine ⟨((singleMatrix B⁻¹).submatrix e e)ᵀ,?_,fun i j =>
    singleMatrix_bound B m b hc bound (e j) (e i),fun i j =>
    singleMatrix_bound B⁻¹ m b hc invbound (e j) (e i)⟩
  change ((singleMatrix B⁻¹).submatrix e e)ᵀ * ((singleMatrix B).submatrix e e)ᵀ = 1
  rw [← Matrix.transpose_mul, Matrix.submatrix_mul_equiv, prod', Matrix.submatrix_one_equiv,
    Matrix.transpose_one]

#print axioms rank61SingleBounds
end Q484.HeightGrid