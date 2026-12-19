import Q484.SignedFull.GridTransformed
import Q484.HeightGrid.Coefficients

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Smooth MvPolynomial Matrix
noncomputable section
variable {I J K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
variable [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable {d L : ℕ} (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

theorem chosenGridDirection_true (σ : F →ₐ[ℚ] K) (z : MarkParam I J → K)
    (hf : aeval (projectMarks z) f = 0) (j : Fin (2*r) → Fin d) :
    eval z (MvPolynomial.map σ.toRingHom (coefficients row col r f a F (e ∘ j))) =
      pureCoordinates (2*r) (direction I J K) (e ∘ j) :=
  congrFun (coefficients_true row col r f a σ z hf) (e ∘ j)

theorem chosenGridDirection (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (x : MarkParam I J → Fin L) :
    U.det ^ (2*r) • globalFullTransform (fun _ : Fin (2*r) =>
      ((markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ).submatrix e e)ᵀ)
      (fun j => σ (eval (fun i => gridNode F (x i)) (coefficients row col r f a F (e ∘ j)))) =
      fun j => gridTensor row col r U f a (some x) (e ∘ j) := by
  have he : σ.comp (aeval (fun i => gridNode F (x i))) = aeval (fullPoint a (some x)) := by
    ext i
    simp [fullPoint, gridPoint, gridNode]
  have h (w : Fin (2*r) → Col I J) :
      σ (eval (fun i => gridNode F (x i)) (coefficients row col r f a F w)) =
      aeval (fullPoint a (some x)) (markedJet row col (2*r)
        (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ)) (rename Sum.inl f) w) := by
    rw [coefficients, ← eval₂_eq_eval_map, ← aeval_def]
    exact DFunLike.congr_fun he _
  simp only [h]
  exact globalFullTransform_increment e row col r U n hn Ω hτ hU f a (some x)

theorem chosenGridDirection_pair (σ : F →ₐ[ℚ] K) (z : MarkParam I J → K)
    (hf : aeval (projectMarks z) f = 0) (j : Fin (2*r) → Fin d) :
    eval z (MvPolynomial.map σ.toRingHom (coefficients row col r f a F (e ∘ j))) =
      σ (pureCoordinates (2*r) (direction I J F) (e ∘ j)) := by
  rw [chosenGridDirection_true e row col r f a σ z hf j]
  unfold pureCoordinates
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases hi : (e ∘ j) i <;> simp [direction, rawFrame, Matrix.one_apply, apply_ite]
#print axioms chosenGridDirection_pair

#print axioms chosenGridDirection_true
#print axioms chosenGridDirection
end
end Q484.HeightGrid

