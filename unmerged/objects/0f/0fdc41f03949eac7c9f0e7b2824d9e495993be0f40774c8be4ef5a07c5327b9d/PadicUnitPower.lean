import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

namespace Q484.Height

theorem padicUnitPower {p : ℕ} [Fact p.Prime] (U : ℚ_[p]) (hU : ‖U‖ = 1) :
    ‖U ^ (p - 1) - 1‖ ≤ 1 / (p : ℝ) := by
  let x : ℤ_[p] := ⟨U, hU.le⟩
  have hx : IsUnit x := PadicInt.isUnit_iff.mpr hU
  have hm : x ^ (p - 1) - 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one (hx.map PadicInt.toZMod).ne_zero
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at hm
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (x ^ (p - 1) - 1) 1).mpr
    (by simpa only [pow_one] using hm)
  simpa only [Nat.cast_one, zpow_neg, zpow_one, one_div] using h

theorem padicUnitPower_two (U : ℚ_[2]) (hU : ‖U‖ = 1) :
    ‖U ^ 2 - 1‖ ≤ (1 : ℝ) / 8 := by
  let x : ℤ_[2] := ⟨U, hU.le⟩
  have hx : IsUnit x := PadicInt.isUnit_iff.mpr hU
  have hm : x ^ 2 - 1 ∈ RingHom.ker (PadicInt.toZModPow 3 : ℤ_[2] →+* ZMod (2 ^ 3)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero]
    obtain ⟨u, hu⟩ := hx.map (PadicInt.toZModPow 3)
    rw [← hu]
    exact (show ∀ a b : ZMod 8, a * b = 1 → a ^ 2 = 1 by decide) u ↑u⁻¹ u.val_inv
  rw [PadicInt.ker_toZModPow] at hm
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (x ^ 2 - 1) 3).mpr hm
  change ‖x ^ 2 - 1‖ ≤ (1 : ℝ) / 8
  norm_num at h ⊢
  exact h

end Q484.Height
