import Q484.SignedFull.ActualRightLift
import Q484.SignedFull.ActualTrimFee

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Smooth Q484.Spectral Q484.Local Q484.Mixed Q484.Tensor Q484.MovingCompare MvPolynomial
set_option maxHeartbeats 2000000

variable {X F V K : Type} [Fintype X] [DecidableEq X] [Field F] [Field K]

theorem physicalCorrectionRank (op : Matrix X X (MvPolynomial V F))
    (corr lift : Matrix X X F) (τ : MvPolynomial V F →+* K) :
    ((op * corr.map (C : F →+* MvPolynomial V F) + lift.map C).map τ - op.map τ).rank ≤
      (1 - corr).rank + lift.rank := by
  let σ := τ.comp (C : F →+* MvPolynomial V F)
  have he : (op * corr.map (C : F →+* MvPolynomial V F) + lift.map C).map τ =
      op.map τ * corr.map σ + lift.map σ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_mul,
      map_sum, σ, RingHom.comp_apply]
  rw [he]
  have h := whole_error_rank σ (Equiv.refl X) lift corr 0 (-(op.map τ))
  rw [sub_zero, neg_mul, mul_sub, mul_one] at h
  have heq : op.map τ * corr.map σ + lift.map σ - op.map τ =
      lift.map σ + -(op.map τ - op.map τ * corr.map σ) := by abel
  rw [heq, Nat.add_comm]
  exact h.trans (Nat.add_le_add (wave_rank_scalar σ lift) le_rfl)

theorem physicalCorrectionFee {c deleted : ℕ} {R : ℝ} (hR : 0 < R)
    (T U : Matrix X X F) (π : Equiv.Perm X)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(c:ℝ)))
    (hu : ((1-U).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(c:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card X)
    (lift : Matrix X X F)
    (hl : lift.rank ≤ deleted + (1-U).rank + (1-waveShear π T).rank)
    (op : Matrix X X (MvPolynomial V F)) (τ : MvPolynomial V F →+* K) :
    let corr := waveShear π T
    let err := (op * corr.map (C : F →+* MvPolynomial V F) + lift.map C).map τ - op.map τ
    (err.rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(1+6*(c:ℝ)) ∧
    (1+6*(c:ℝ) ≤ R → (err.rank:ℝ)*R^30 ≤ Fintype.card X) := by
  intro corr err
  have he : 1-waveShear π T = (1-T).submatrix π π := by
    ext i j : 1
    simp only [waveShear,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq]
  have hr : err.rank ≤ (1-waveShear π T).rank + (deleted + (1-U).rank + (1-waveShear π T).rank) :=
    (physicalCorrectionRank op corr lift τ).trans (Nat.add_le_add le_rfl hl)
  rw [he,Matrix.rank_submatrix] at hr
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr) (pow_nonneg hR.le 31)
  simp only [Nat.cast_add] at hh
  have fee : (err.rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(1+6*(c:ℝ)) := by
    linarith only [hh,ht,hu,hd]
  refine ⟨fee,fun hc => ?_⟩
  apply le_of_mul_le_mul_right _ hR
  rw [mul_assoc,← pow_succ]
  exact fee.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))

end Q484.HeightGrid
