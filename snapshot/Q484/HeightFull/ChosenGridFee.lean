import Q484.SignedFull.PhysicalCorrectionRank
import Q484.HeightFull.ChosenEraseRows
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Smooth Q484.Spectral Q484.Local Q484.Mixed Q484.Tensor Q484.MovingCompare MvPolynomial
set_option maxHeartbeats 2000000

variable {X F V : Type} [Fintype X] [DecidableEq X] [Field F]

theorem chosenGridFee {c s₀ deleted : ℕ} {R : ℝ} (hR : 0 < R)
    (T lift : Matrix X X F) (π : Equiv.Perm X)
    (bad : Finset X) (hbad : bad.card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(s₀:ℝ)))
    (hl : (lift.rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 + (Fintype.card X:ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card X)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ R)
    (op : Matrix X X (MvPolynomial V F)) (τ : MvPolynomial V F →+* ℂ) :
    let corr := waveShear π T
    let err := (eraseRows bad op * corr.map (C : F →+* MvPolynomial V F) + lift.map C).map τ - op.map τ
    (err.rank:ℝ) ≤ 1*(R^30)⁻¹*Fintype.card X := by
  intro corr err
  have he : 1-waveShear π T = (1-T).submatrix π π := by
    ext i j : 1
    simp only [waveShear,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq]
  have hr : ((eraseRows bad op).map τ - op.map τ).rank ≤ deleted := by
    refine le_trans (rank_rows bad _ ?_) hbad
    intro i hi j
    simp [eraseRows,hi]
  have hh : err.rank ≤ (1-waveShear π T).rank + lift.rank + deleted := by
    let B := (eraseRows bad op).map τ
    rw [show err = (err + op.map τ - B) + (B - op.map τ) by abel]
    refine (rankSumBound _ _).trans (Nat.add_le_add ?_ hr)
    unfold err
    rw [sub_add_cancel]
    exact physicalCorrectionRank _ _ _ _
  rw [he,Matrix.rank_submatrix] at hh
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hh) (pow_nonneg hR.le 31)
  simp only [Nat.cast_add] at h
  rw [one_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hR
  rw [mul_assoc,← pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Fintype.card X)))
  refine h.trans ?_
  rw [add_mul, add_mul]
  refine (add_le_add (add_le_add ht hl) hd).trans ?_
  rw [← add_assoc]
  linarith only [hd]
#print axioms chosenGridFee
theorem chosenGridFeeEval {c s₀ deleted : ℕ} {R : ℝ} (hR : 0 < R)
    (T lift : Matrix X X F) (π : Equiv.Perm X)
    (bad : Finset X) (hbad : bad.card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(s₀:ℝ)))
    (hl : (lift.rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 + (Fintype.card X:ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card X)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ R)
    (op : Matrix X X (MvPolynomial V F)) (site : V → F) (σ : F →+* ℂ) :
    let corr := waveShear π T
    let repl := eraseRows bad op * corr.map (C : F →+* MvPolynomial V F) + lift.map C
    (((repl.map (eval site)).map σ - (op.map (eval site)).map σ).rank:ℝ) ≤
      1*(R^30)⁻¹*Fintype.card X :=
  chosenGridFee hR T lift π bad hbad ht hl hd hc op (σ.comp (eval site))
#print axioms chosenGridFeeEval
end Q484.HeightGrid
