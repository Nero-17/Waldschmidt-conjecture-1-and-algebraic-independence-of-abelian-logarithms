import Q484.SignedFull.SingleTowerLift43

namespace Q484.CompareFull.Split
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

theorem singleTowerLiftUniform43 {J G V F K : Type} [Fintype J] [Fintype G]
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
    (lift.rank : ℝ) * R^31 ≤
      (Fintype.card (J × G) : ℝ) * (1 + 2*(c:ℝ) + 2*(s:ℝ)) := by
  have h := singleTowerLift43 hr except count v σ A U T lift Dstar D good approx c s hu ht
  have hfloor : (7 : ℝ) ≤ (⌊R⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one R]
  have hR : 1 ≤ R := by linarith
  have h4 : R^4 ≤ (⌊R⌋₊ : ℝ)^5 := by
    calc
      R^4 ≤ ((3 / 2 : ℝ) * (⌊R⌋₊ : ℝ))^4 :=
        pow_le_pow_left₀ (by linarith) (by linarith [Nat.lt_floor_add_one R]) _
      _ = (3 / 2 : ℝ)^4 * (⌊R⌋₊ : ℝ)^4 := mul_pow _ _ _
      _ ≤ (⌊R⌋₊ : ℝ) * (⌊R⌋₊ : ℝ)^4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (⌊R⌋₊ : ℝ)^5 := by ring
  have hp : R^31 ≤ (⌊R⌋₊ : ℝ)^40 := by
    calc
      R^31 ≤ R^32 := pow_le_pow_right₀ hR (by decide)
      _ = (R^4)^8 := by ring
      _ ≤ ((⌊R⌋₊ : ℝ)^5)^8 := pow_le_pow_left₀ (by positivity) h4 _
      _ = (⌊R⌋₊ : ℝ)^40 := by ring
  have hd : ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ) *
      (⌊R⌋₊ : ℝ)^40 ≤ (Fintype.card (J × G) : ℝ) := by
    rw [Fintype.card_prod]
    exact_mod_cast (show Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) * ⌊R⌋₊^40 ≤
        Fintype.card J * Fintype.card G by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  refine h.trans ?_
  have hb := (mul_le_mul_of_nonneg_left hp
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J * (Fintype.card G / ⌊R⌋₊^40)))).trans hd
  linarith only [hb]

end Q484.CompareFull.Split
