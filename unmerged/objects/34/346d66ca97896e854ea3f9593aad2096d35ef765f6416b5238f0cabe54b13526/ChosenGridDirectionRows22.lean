import Q484.SignedFull.GridTransformed
import Q484.HeightGrid.Coefficients

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Smooth MvPolynomial Matrix
noncomputable section
variable {I J K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
variable [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable {d L : ℕ} (e : Fin d → Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

theorem chosenGridDirection_trueRows22 (σ : F →ₐ[ℚ] K) (z : MarkParam I J → K)
    (hf : aeval (projectMarks z) f = 0) (j : Fin (2*r) → Fin d) :
    eval z (MvPolynomial.map σ.toRingHom (coefficients row col r f a F (e ∘ j))) =
      pureCoordinates (2*r) (direction I J K) (e ∘ j) :=
  congrFun (coefficients_true row col r f a σ z hf) (e ∘ j)

theorem chosenGridDirection_pairRows22 (σ : F →ₐ[ℚ] K) (z : MarkParam I J → K)
    (hf : aeval (projectMarks z) f = 0) (j : Fin (2*r) → Fin d) :
    eval z (MvPolynomial.map σ.toRingHom (coefficients row col r f a F (e ∘ j))) =
      σ (pureCoordinates (2*r) (direction I J F) (e ∘ j)) := by
  rw [chosenGridDirection_trueRows22 e row col r f a σ z hf j]
  unfold pureCoordinates
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases hi : (e ∘ j) i <;> simp [direction, rawFrame, Matrix.one_apply, apply_ite]
#print axioms chosenGridDirection_pairRows22

#print axioms chosenGridDirection_trueRows22
end
end Q484.HeightGrid


