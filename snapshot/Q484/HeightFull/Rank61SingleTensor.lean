import Q484.HeightFull.Rank61SingleSelect
import Q484.HeightFull.Rank61SingleDirection

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Smooth MvPolynomial Matrix
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1600000 in
theorem rank61SingleTensor {d L : ℕ} (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) {F : Type} [Field F] [CharZero F]
    (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (x : MarkParam I J → Fin L) :
    let B := markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ
    globalFullTransform (fun _ : Fin (2*r) => U.det • ((singleMatrix B).submatrix e e)ᵀ)
      (fun j => σ (eval (fun i => gridNode F (x i))
        (coefficients row col r f a F (selectCol ∘ e ∘ j)))) =
      fun j => gridTensor row col r U f a (some x) (selectCol ∘ e ∘ j) := by
  intro B
  have sm : singleMatrix (U.det • B) = U.det • singleMatrix B := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [singleMatrix_apply, Matrix.smul_mulVec, Matrix.smul_mulVec, singleMatrix_apply]
    rfl
  have he : σ.comp (aeval (fun i => gridNode F (x i))) = aeval (fullPoint a (some x)) := by
    ext i
    simp [fullPoint, gridPoint, gridNode]
  have h (w : Fin (2*r) → Col I J) :
      σ (eval (fun i => gridNode F (x i)) (coefficients row col r f a F w)) =
      aeval (fullPoint a (some x)) (markedJet row col (2*r)
        (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ)) (rename Sum.inl f) w) := by
    rw [coefficients, ← eval₂_eq_eval_map, ← aeval_def]
    exact DFunLike.congr_fun he _
  funext u
  have eq := rank61SingleSelect e (U.det • B)
    (rank61SelectedIncrement row col (fullPoint a (some x)) n hn Ω U hτ U.det)
    (fun w : Fin (2*r) → Col I J =>
      σ (eval (fun i => gridNode F (x i)) (coefficients row col r f a F w))) u
  rw [sm, show U.det • B = _ from
    markedIncrementMatrix_eq row col (fullPoint a (some x)) n hn Ω U hτ hU] at eq
  simp only [h] at eq ⊢
  exact eq

#print axioms rank61SingleTensor
end Q484.HeightGrid
