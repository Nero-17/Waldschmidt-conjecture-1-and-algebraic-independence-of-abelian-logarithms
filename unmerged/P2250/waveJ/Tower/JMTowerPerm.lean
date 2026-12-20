import Q484.Local.ReindexCorrection

namespace Q484.Local

variable {I D F W : Type} [Field F] [DecidableEq D] {t c : ℕ}

theorem towerCorrectionRelabel (e : I ≃ Fin t × D) (p : Equiv.Perm I)
    (V : Matrix (Fin c) (Fin t) F) :
    (reindexedCorrection e V).submatrix p p =
      reindexedCorrection (p.trans e) V := by
  rfl

theorem towerCorrectionSameDefect [Fintype I] [DecidableEq I] [Fintype D]
    (e : W → I ≃ Fin t × D) (V : Matrix (Fin c) (Fin t) F) (v w : W) :
    (1 - reindexedCorrection (e v) V).rank =
      (1 - reindexedCorrection (e w) V).rank := by
  let p := (e v).trans (e w).symm
  have h : 1 - reindexedCorrection (e v) V =
      (1 - reindexedCorrection (e w) V).submatrix p p := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq, reindexedCorrection, p, Equiv.trans_apply,
      Equiv.apply_symm_apply]
  rw [h, Matrix.rank_submatrix]

theorem towerCorrectionFamily31 [Fintype I] [DecidableEq I] [Fintype D]
    (e : W → I ≃ Fin t × D) (V : Matrix (Fin c) (Fin t) F)
    (w : W) (r : ℝ) (s : ℕ)
    (h : ((1 - reindexedCorrection (e w) V).rank : ℝ) * r^31 ≤
      (Fintype.card I : ℝ) * (2 * (s : ℝ))) :
    ∀ v, ((1 - reindexedCorrection (e v) V).rank : ℝ) * r^31 ≤
      (Fintype.card I : ℝ) * (2 * (s : ℝ)) := by
  intro v
  rw [towerCorrectionSameDefect e V v w]
  exact h

#print axioms towerCorrectionFamily31
end Q484.Local
