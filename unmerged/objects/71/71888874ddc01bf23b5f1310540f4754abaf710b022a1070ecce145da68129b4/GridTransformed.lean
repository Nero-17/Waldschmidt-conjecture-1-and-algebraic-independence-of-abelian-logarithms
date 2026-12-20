import Q484.HeightGrid.SamplesMatrix
import Q484.HeightGrid.JetTransport
import Q484.Smooth.GlobalFull

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Smooth MvPolynomial Matrix
noncomputable section

theorem globalFullTransform_tensor {A : Type} [Fintype A] [DecidableEq A]
    {k d : ℕ} (e : Fin d ≃ A) (D : Matrix A A ℂ)
    (h : (Fin k → A) → ℂ) :
    globalFullTransform (fun _ : Fin k => (D.submatrix e e)ᵀ)
      (fun j => h (e ∘ j)) = fun i => tensorAction k D h (e ∘ i) := by
  funext i
  change (∑ j : Fin k → Fin d, (∏ a, D (e (i a)) (e (j a))) * h (e ∘ j)) =
    ∑ j : Fin k → A, (∏ a, D (e (i a)) (j a)) * h j
  exact Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin k)) e)
    (fun j => (∏ a, D (e (i a)) (j a)) * h j)

variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem globalFullTransform_marked {d L : ℕ} (e : Fin d ≃ Col I J)
    (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (i : Option (MarkParam I J → Fin L)) :
    globalFullTransform (fun _ : Fin (2*r) =>
      ((samplePeriodMatrix I J U * shearMatrix row col (fullPoint a i)).submatrix e e)ᵀ)
      (fun j => aeval (fullPoint a i)
        (markedJet row col (2*r) (fun b => (((Sum.elim a (0 : I → ℤ) b) : ℤ) : ℚ))
          (rename Sum.inl f) (e ∘ j))) =
      fun j => gridTensor row col r U f a i (e ∘ j) := by
  exact globalFullTransform_tensor e _ (fun w => aeval (fullPoint a i)
    (markedJet row col (2*r) (fun b => (((Sum.elim a (0 : I → ℤ) b) : ℤ) : ℚ))
      (rename Sum.inl f) w))
theorem globalFullTransform_increment {d L : ℕ} (e : Fin d ≃ Col I J)
    (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (i : Option (MarkParam I J → Fin L)) :
    U.det ^ (2*r) • globalFullTransform (fun _ : Fin (2*r) =>
      ((markedIncrementMatrix row col (fullPoint a i) n hn Ω U hτ).submatrix e e)ᵀ)
      (fun j => aeval (fullPoint a i)
        (markedJet row col (2*r) (fun b => (((Sum.elim a (0 : I → ℤ) b) : ℤ) : ℚ))
          (rename Sum.inl f) (e ∘ j))) =
      fun j => gridTensor row col r U f a i (e ∘ j) := by
  rw [← globalFullTransform_marked e row col r U f a i,
    ← markedIncrementMatrix_eq row col (fullPoint a i) n hn Ω U hτ hU]
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, globalFullTransform, Matrix.transpose_apply,
    Matrix.submatrix_apply, Matrix.smul_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum, mul_assoc]
end
end Q484.HeightGrid
