import Q484.SignedFull.SinglePaidMaskLift43
import Q484.SignedFull.ActualRightLift

namespace Q484.CompareFull.Split
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed
open scoped Classical

theorem singleTowerLift43 {J G V F K : Type} [Fintype J] [Fintype G]
    [DecidableEq (J × G)] [Field F] [Field K]
    {R : ℝ} (hr : 8 ≤ R) (except : V → Finset G)
    (count : ∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card G)
    (v : V) (σ : F →+* K)
    (A U T lift : Matrix (J × G) (J × G) F)
    (Dstar D : Matrix (J × G) (J × G) K)
    (good : ∀ i j, i.2 ∉ except v → A.map σ i j = Dstar i j)
    (approx : lift.rank ≤ ((A * U).map σ - Dstar + D * (1 - T.map σ)).rank)
    (c s : ℕ)
    (hu : ((1-U).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)))
    (ht : ((1-T).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(s:ℝ))) :
    (lift.rank : ℝ)*R^31 ≤
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ)*R^31 +
      (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ)) := by
  have hmask := singlePaidMaskLift43 hr except count v (A.map σ - Dstar)
    (fun i j h => by rw [Matrix.sub_apply, good i j h, sub_self]) 0 0
  simp only [Nat.cast_zero, mul_zero, add_zero] at hmask
  have he : (A * U).map σ - Dstar + D * (1 - T.map σ) =
      (A.map σ - Dstar) + (-A.map σ) * ((1-U).map σ) + D * ((1-T).map σ) := by
    have hmap : ∀ M : Matrix (J × G) (J × G) F, (1-M).map σ = 1-M.map σ := by
      intro M
      ext i j
      simp [Matrix.one_apply, apply_ite σ]
    have hmul : (A * U).map σ = A.map σ * U.map σ := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hmul, hmap, hmap, neg_mul, mul_sub, mul_one]
    abel
  rw [he] at approx
  have hb := approx.trans ((Matrix.rank_add_le _ _).trans
    (Nat.add_le_add ((Matrix.rank_add_le _ _).trans
      (Nat.add_le_add le_rfl ((Matrix.rank_mul_le_right _ _).trans
        (wave_rank_scalar σ (1-U)))))
      ((Matrix.rank_mul_le_right _ _).trans (wave_rank_scalar σ (1-T)))))
  have hR : 0 ≤ R := by linarith
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hb)
    (show 0 ≤ R^31 by positivity)
  push_cast at h hmask ⊢
  linarith

#print axioms singleTowerLift43
end Q484.CompareFull.Split
