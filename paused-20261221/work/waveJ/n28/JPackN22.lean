import N22Disk

namespace Q484.N22Disk

noncomputable def matrixSeries₂ {K : Type*} [NormedField K]
    (a : ℕ → Matrix (Fin 2) (Fin 2) K) (z : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j => ∑' n, a n i j * z ^ n

theorem matrixSeries₂_inverse {K : Type*} [NormedField K] [CompleteSpace K] {q : ℕ}
    (hq : 1 < q) (M : ℕ → ℝ) (h0 : M 0 = 1)
    (hr : ∀ n, 0 < n → M n ≤ (q : ℝ) * M (n / q))
    (a : ℕ → Matrix (Fin 2) (Fin 2) K) (ha : ∀ n i j, ‖a n i j‖ ≤ M n)
    {z : K} (hz : ‖z‖ < 1) (hdet : (matrixSeries₂ a z).det = 1) :
    (∀ i j, Summable (fun n => a n i j * z ^ n)) ∧
    (∀ i j, HasSum (fun n => (a n).adjugate i j * z ^ n) ((matrixSeries₂ a z)⁻¹ i j)) := by
  have hadj : ∀ n i j, ‖(a n).adjugate i j‖ ≤ M n := by
    intro n i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> apply ha
  have he : matrixSeries₂ (fun n => (a n).adjugate) z = (matrixSeries₂ a z)⁻¹ := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixSeries₂, Matrix.adjugate_fin_two, neg_mul, tsum_neg]
  refine ⟨fun i j => converges hq M h0 hr (fun n => a n i j) (fun n => ha n i j) hz,?_⟩
  intro i j
  rw [← he]
  exact (converges hq M h0 hr (fun n => (a n).adjugate i j) (fun n => hadj n i j) hz).hasSum

end Q484.N22Disk
