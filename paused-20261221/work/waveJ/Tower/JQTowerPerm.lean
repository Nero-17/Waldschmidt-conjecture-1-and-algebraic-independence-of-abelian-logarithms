import Q484.Local.GroupedCorrection
import Q484.Local.WaveShear

namespace Q484.Local
open MvPolynomial

variable {W G I D F V S : Type} [Field F] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]

theorem groupedTowerSecondCorrection
    (t : G → ℕ) (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (U : Matrix I I F) (p : W → Equiv.Perm I) (bad : W → Finset I)
    (c : ℕ) (hU : (1 - U).rank ≤ ∑ _g : G, c * Fintype.card D) :
    ∀ w, (1 - waveShear (p w) U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      ∀ u i j,
        ((Matrix.of fun a b => if a ∈ bad w then (0 : MvPolynomial V F)
          else waveShear (p w) (sumGrid idx (raw u)) a b) *
          (waveShear (p w) U).map (C : F →+* MvPolynomial V F)) i j =
        if i ∈ bad w then 0 else
          (sumGrid idx (raw u) * U.map (C : F →+* MvPolynomial V F)) (p w i) (p w j) := by
  intro w
  constructor
  · have h : 1 - waveShear (p w) U = (1 - U).submatrix (p w) (p w) := by
      ext i j
      simp only [waveShear, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
        Equiv.apply_eq_iff_eq]
    rw [h, Matrix.rank_submatrix]
    exact hU
  · intro u i j
    by_cases hi : i ∈ bad w
    · simp [Matrix.mul_apply, hi]
    · rw [if_neg hi]
      have he := congrArg (fun M : Matrix I I (MvPolynomial V F) => M i j)
        (waveShear_polynomial (p w) (sumGrid idx (raw u)) U)
      simp only [Matrix.mul_apply, Matrix.of_apply, if_neg hi]
      simpa only [waveShear, Matrix.submatrix_apply, Matrix.mul_apply] using he

#print axioms groupedTowerSecondCorrection
end Q484.Local
