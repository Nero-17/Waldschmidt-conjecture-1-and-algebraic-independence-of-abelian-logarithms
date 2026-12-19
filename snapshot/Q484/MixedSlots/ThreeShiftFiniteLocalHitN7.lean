import Q484.MixedSlots.ThreeShiftFiniteBallN7
import Q484.MixedSlots.ThreeShiftFiniteQuadN7

namespace Q484.MixedSlots

theorem threeShiftFiniteLocalHitN7 {E K : Type} [AddCommGroup E]
    [NormedField K] [IsUltrametricDist K]
    (N : ℕ) (hit : E → Prop) (center : E) (U : Set E) (T : E → K)
    (F : PowerSeries K) (hne : (N : K) ≠ 0) (hN : ‖(N : K)‖ ≤ 1)
    (zero : (0 : E) ∈ U) (origin : T 0 = 0)
    (faith : ∀ x ∈ U, T x = 0 → x = 0)
    (difference : ∀ x y, x ∈ U → y ∈ U → ‖T x‖ < 1 → ‖T y‖ < 1 →
      x - y ∈ U ∧ ‖T (x - y) - (T x - T y)‖ ≤ (max ‖T x‖ ‖T y‖)^2)
    (hzero : PowerSeries.coeff 0 F = 0)
    (hlinear : PowerSeries.coeff 1 F = (N : K))
    (hint : ∀ n : ℕ, 2 ≤ n → ‖PowerSeries.coeff n F‖ ≤ 1)
    (eval : ∀ x ∈ U, ‖T x‖ < ‖(N : K)‖ →
      HasSum (fun n : ℕ => PowerSeries.coeff n F * T x ^ n) (T (N • x)))
    (inside : ∀ y, hit y → y - center ∈ U ∧ ‖T (y - center)‖ < ‖(N : K)‖) :
    ∀ y z, hit y → hit z → N • (y-z) = 0 → y = z := by
  obtain ⟨ball, mem⟩ := threeShiftFiniteBallN7 U T N zero origin hne hN
    (fun a b => by
      rw [sub_eq_add_neg]
      simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)) difference
  intro y z hy hz kill
  have hd := ball.sub_mem ((mem _).mpr (inside y hy)) ((mem _).mpr (inside z hz))
  rw [sub_sub_sub_cancel_right] at hd
  obtain ⟨hu, hs⟩ := (mem _).mp hd
  have hq := threeShiftFiniteQuadN7 N F (T (y-z)) (T (N • (y-z)))
    hzero hlinear hint (hs.le.trans hN) (eval _ hu hs)
  rw [kill, origin, zero_sub, norm_neg, norm_mul, pow_two] at hq
  apply sub_eq_zero.mp
  apply faith _ hu
  by_contra h
  exact (not_lt_of_ge hq) (mul_lt_mul_of_pos_right hs (norm_pos_iff.mpr h))

#print axioms threeShiftFiniteLocalHitN7
end Q484.MixedSlots
