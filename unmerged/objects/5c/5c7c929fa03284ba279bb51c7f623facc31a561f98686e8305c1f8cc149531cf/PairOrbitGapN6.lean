import Q484.Tensor.UniformFiberCost
import Q484.Scales.CoordinateWave

namespace Q484.JointCrystal
open Q484.Scales Q484.Smooth Q484.Tensor
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1100

theorem pairOrbitGapN6 {Y A I : Type} [Fintype Y] [Fintype A] [Fintype I]
    (m U S r : ℕ) (hu : 2 ≤ U) (hr : 0 < r)
    (hS : S ≤ Fintype.card A * Fintype.card I) :
    let V := U*((waveIndices (gridY m)).card+1)
    let a := uniformActive S r V
    let size := Fintype.card ((Y × Fin a) × Fin r)
    let gap := size - Fintype.card ((Y × A) × I)
    r*V^1000 ≤ S → (gap:ℝ)*smoothR m^3 ≤ size := by
  intro V a size gap hs
  have hv : 2 ≤ V := hu.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hV : (1:ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
  have hR : smoothR m ≤ (V:ℝ) := by
    have h : smoothR m ≤ (((waveIndices (gridY m)).card+1 : ℕ):ℝ) := by
      rw [waveIndices, Finset.card_range, gridY_cube]
      push_cast
      linarith [Nat.lt_floor_add_one (smoothR m / 2)]
    exact h.trans (by exact_mod_cast (Nat.le_mul_of_pos_left
      ((waveIndices (gridY m)).card+1) (show 0 < U by omega)))
  have hpow : smoothR m^3 ≤ (V:ℝ)^700 :=
    (pow_le_pow_left₀ (smoothR_pos m).le hR 3).trans (pow_le_pow_right₀ hV (by decide))
  obtain ⟨lo,hi⟩ := uniform_shape hr hv hs
  let y := Fintype.card Y
  have sz : size = y*(a*r) := by simp [size,y,mul_assoc]
  have lower : y*S ≤ size := sz.symm ▸ Nat.mul_le_mul_left y lo
  have upper : (size:ℝ) ≤ (y:ℝ)*S*(1+1/(V:ℝ)^700) := by
    rw [sz, Nat.cast_mul, Nat.cast_mul, mul_assoc (y:ℝ) (S:ℝ)]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  have hsub : gap ≤ size - y*S := by
    unfold gap
    simp only [Fintype.card_prod, mul_assoc]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left y hS) size
  have vp : 0 < (V:ℝ)^700 := pow_pos (by linarith) _
  have hg : (gap:ℝ) ≤ ((y:ℝ)*S)/(V:ℝ)^700 := by
    have h : (gap:ℝ) ≤ ((size - y*S:ℕ):ℝ) := by exact_mod_cast hsub
    rw [Nat.cast_sub lower, Nat.cast_mul] at h
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one] at upper
    linarith
  exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg gap)).trans
    (((le_div_iff₀ vp).mp hg).trans (by exact_mod_cast lower))

#print axioms pairOrbitGapN6
end Q484.JointCrystal
