import Q484.SignedFull.SinglePaidMaskLift43
import Q484.SignedFull.ActualRightLift

namespace Q484.CompareFull.Split
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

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
  have hb : lift.rank ≤ (A.map σ - Dstar).rank + (1-U).rank + (1-T).rank :=
    by
      have bound := whole_both_rank σ (Equiv.refl (J × G)) A U T Dstar D
        (A.map σ - Dstar).rank le_rfl
      have ident : waveShear (Equiv.refl (J × G)) T = T := by rfl
      rw [ident] at bound
      exact approx.trans bound
  have hR : 0 ≤ R := le_trans (by norm_num : (0 : ℝ) ≤ 8) hr
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hb)
    (show 0 ≤ R^31 by positivity)
  rw [Nat.cast_add, Nat.cast_add, add_mul, add_mul] at h
  refine h.trans ?_
  simpa only [mul_add, add_assoc] using add_le_add (add_le_add hmask hu) ht

#print axioms singleTowerLift43
end Q484.CompareFull.Split
