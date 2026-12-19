import Mathlib

namespace Q484.MixedSlots

theorem threeShiftFiniteBallN7 {E K : Type} [AddCommGroup E] [NormedField K]
    (U : Set E) (T : E → K) (N : ℕ)
    (zero : (0 : E) ∈ U) (origin : T 0 = 0)
    (hne : (N : K) ≠ 0) (hN : ‖(N : K)‖ ≤ 1)
    (ultra : ∀ a b : K, ‖a - b‖ ≤ max ‖a‖ ‖b‖)
    (difference : ∀ x y, x ∈ U → y ∈ U → ‖T x‖ < 1 → ‖T y‖ < 1 →
      x - y ∈ U ∧ ‖T (x - y) - (T x - T y)‖ ≤ (max ‖T x‖ ‖T y‖)^2) :
    ∃ B : AddSubgroup E, ∀ x, x ∈ B ↔ x ∈ U ∧ ‖T x‖ < ‖(N : K)‖ := by
  let S : Set E := {x | x ∈ U ∧ ‖T x‖ < ‖(N : K)‖}
  have hz : (0 : E) ∈ S := ⟨zero, by rw [origin, norm_zero]; exact norm_pos_iff.mpr hne⟩
  have hsub : ∀ x y : E, x ∈ S → y ∈ S → x-y ∈ S := by
    intro x y hx hy
    obtain ⟨hu, hq⟩ := difference x y hx.1 hy.1 (hx.2.trans_le hN) (hy.2.trans_le hN)
    have hm := max_lt hx.2 hy.2
    have hm0 : 0 ≤ max ‖T x‖ ‖T y‖ := le_max_of_le_left (norm_nonneg _)
    have hs : (max ‖T x‖ ‖T y‖)^2 ≤ max ‖T x‖ ‖T y‖ := by
      rw [sq]
      exact mul_le_of_le_one_right hm0 (hm.trans_le hN).le
    refine ⟨hu, ?_⟩
    have h := ultra (T x - T y) ((T x - T y) - T (x - y))
    rw [sub_sub_cancel, norm_sub_rev (T x - T y) (T (x - y))] at h
    exact h.trans_lt (max_lt ((ultra _ _).trans_lt hm) ((hq.trans hs).trans_lt hm))
  refine ⟨{ carrier := S
            zero_mem' := hz
            neg_mem' := fun {x} hx => by simpa using hsub 0 x hz hx
            add_mem' := fun {x y} hx hy => by
              simpa using hsub x (0-y) hx (hsub 0 y hz hy) }, fun _ => Iff.rfl⟩

#print axioms threeShiftFiniteBallN7
end Q484.MixedSlots
