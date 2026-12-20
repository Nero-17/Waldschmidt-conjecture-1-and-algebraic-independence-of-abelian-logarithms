import Q484.SignedFull.EtaJointCost

namespace Q484.HeightGrid
open Q484.Scales Filter Real
set_option maxHeartbeats 1500000

theorem retainedSideCost {P R a : ℝ} (hp : 1 ≤ P) (hr : 8 ≤ R) (ha : 0 ≤ a) :
    ((3 * (⌈P * R ^ a⌉₊ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ P*R^(a + 41) := by
  have hr₀ : 0 < R := by linarith
  have hpr : 1 ≤ P * R ^ a :=
    one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow (by linarith) ha)
  have hu : (⌈P * R ^ a⌉₊ : ℝ) ≤ 2 * (P * R ^ a) := by
    linarith only [hpr, Nat.ceil_lt_add_one (zero_le_one.trans hpr)]
  have hv : (⌊R⌋₊ : ℝ) ^ 40 ≤ R ^ 40 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr₀.le) _
  push_cast
  calc
    _ ≤ 3 * ((2 * (P * R ^ a)) * R ^ 40) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hv (by positivity)
          (mul_nonneg (by norm_num) (zero_le_one.trans hpr))) (by norm_num)
    _ = 6 * ((P * R ^ a) * R ^ 40) := by ring
    _ ≤ R * ((P * R ^ a) * R ^ 40) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hr₀, show R ^ (41:ℝ) = R ^ (41:ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast R 41]
      ring

theorem retainedSplitParameters (k d₀ t b : ℕ) (accuracy : ℝ) :
    ∃ c cost z loss side : ℝ,
      ((2*(k+65):ℕ):ℝ) ≤ c ∧ 0 < c ∧ 41 ≤ z ∧ 10*c ≤ z ∧
      ((d₀+7+2+8:ℕ):ℝ) ≤ cost ∧ 0 ≤ cost ∧ cost ≤ z ∧ 6*z+1 ≤ loss ∧
      0 ≤ max (loss+3) accuracy + 4 ∧ 0 ≤ side ∧
      ∀ P R : ℝ, 1 ≤ P → 8 ≤ R →
        let s := ((d₀+7+2+6:ℕ):ℝ) + 1
        let ℓ := ⌈P * R ^ (s + (max (loss+3) accuracy + 4) + (t : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
        ((3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ P*R^side := by
  let c := ((2*(k+65):ℕ):ℝ)
  let cost := ((d₀+7+2+8:ℕ):ℝ)
  let z := 41 + 10*c + cost
  let loss := 6*z + 1
  let a := ((d₀+7+2+6:ℕ):ℝ) + 1 + (max (loss+3) accuracy + 4) +
    (t : ℝ) + 70 + ((b:ℝ)+1) + 1
  have hc : 0 < c := by unfold c; positivity
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have hz : 41 ≤ z := by unfold z; linarith
  have hm : 0 ≤ max (loss+3) accuracy + 4 := by
    have := le_max_left (loss+3) accuracy
    unfold loss at *
    linarith
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨c,cost,z,loss,a+41,le_rfl,hc,hz,?_,le_rfl,hcost,?_,le_rfl,hm,by positivity,?_⟩
  · unfold z; linarith
  · unfold z; linarith
  · intro P R hp hr
    exact retainedSideCost hp hr ha

end Q484.HeightGrid
