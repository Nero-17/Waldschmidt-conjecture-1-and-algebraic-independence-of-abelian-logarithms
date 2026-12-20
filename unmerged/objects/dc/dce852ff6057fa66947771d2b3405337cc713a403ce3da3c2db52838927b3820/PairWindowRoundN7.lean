import Q484.JointCrystal.PairWindowSideN7
import Q484.Scales.TensorScale

namespace Q484.JointCrystal
open Q484.Scales

theorem pairWindowRoundN7 {m k₁ d L b : ℕ}
    (hk : 2 ≤ k₁) (hy : 2 ≤ gridY m) (hL : 0 < L)
    (hcut : L ≤ m * ⌈smoothR m⌉₊^b)
    (hscale : ⌈smoothR m⌉₊^(b + 40) ≤ m)
    (hslots : (16 : ℝ) * ((d * k₁ * ⌈X m ^ 3⌉₊ : ℕ) : ℝ) ≤ smoothR m) :
    let R := ⌈gridY m⌉₊
    let k := d * k₁ * Fintype.card (Fin ⌈X m ^ 3⌉₊)
    let side := ⌈(L : ℝ) * smoothR m ^ 40⌉₊
    (gridY m ≤ (R : ℝ) ∧ (R : ℝ) < gridY m + 1) ∧
    (smoothR m ≤ (R : ℝ)^3 ∧ (R : ℝ) ≤ smoothR m) ∧
    ((L : ℝ) * smoothR m ^ 40 ≤ (side : ℝ) ∧
      (side : ℝ) ≤ 3 * ((L : ℝ) * smoothR m ^ 40)) ∧
    0 < side ∧ side ≤ m^k₁ ∧ 4 * R^3 * (4*k*L) ≤ side := by
  intro R k side
  have h₀ : 0 ≤ gridY m := by linarith
  have lo : gridY m ≤ (R : ℝ) := Nat.le_ceil _
  have hi : (R : ℝ) < gridY m + 1 := Nat.ceil_lt_add_one h₀
  have cube : smoothR m ≤ (R : ℝ)^3 := by
    rw [← gridY_cube]
    exact pow_le_pow_left₀ h₀ lo _
  have small : (R : ℝ) ≤ smoothR m := by
    rw [← gridY_cube]
    nlinarith [mul_nonneg (show 0 ≤ gridY m - 2 by linarith)
      (show 0 ≤ gridY m ^ 2 + 2 * gridY m + 3 by positivity)]
  have hR : 0 < R := Nat.ceil_pos.mpr (by linarith : 0 < gridY m)
  have hS : 0 < ⌈smoothR m⌉₊ := Nat.ceil_pos.mpr (smoothR_pos m)
  have hRS : R ≤ ⌈smoothR m⌉₊ := Nat.ceil_le_ceil (lo.trans small)
  have slot : 16 * k ≤ R^37 := by
    have h : 16 * k ≤ R^3 := by
      dsimp only [k]
      rw [Fintype.card_fin]
      exact_mod_cast hslots.trans cube
    exact h.trans (Nat.pow_le_pow_right hR (by decide : 3 ≤ 37))
  have budget := pairWindowSideN7 hk hS hL hcut hscale
    (slot.trans (Nat.pow_le_pow_left hRS 37))
  have length : 1 ≤ (L : ℝ) * smoothR m ^ 40 := by
    have hl : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
    exact one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by linarith))
  have lower : (L : ℝ) * smoothR m ^ 40 ≤ (side : ℝ) := Nat.le_ceil _
  have upper : side ≤ L * ⌈smoothR m⌉₊^40 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smoothR_pos m).le
      (Nat.le_ceil _) _) (by positivity)
  refine ⟨⟨lo,hi⟩,⟨cube,small⟩,⟨lower,?_⟩, Nat.ceil_pos.mpr (by linarith),
    upper.trans budget.2.1, ?_⟩
  · have h : (side : ℝ) < (L : ℝ) * smoothR m ^ 40 + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  · have h : L * R^40 ≤ side := by
      have h' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 40)
        (Nat.cast_nonneg (α := ℝ) L)).trans lower
      exact_mod_cast h'
    exact (show 4 * R^3 * (4*k*L) ≤ L * R^40 from calc
      _ = L * R^3 * (16*k) := by ring
      _ ≤ L * R^3 * R^37 := Nat.mul_le_mul_left _ slot
      _ = L * R^40 := by rw [mul_assoc, ← pow_add]).trans h

#print axioms pairWindowRoundN7
end Q484.JointCrystal
