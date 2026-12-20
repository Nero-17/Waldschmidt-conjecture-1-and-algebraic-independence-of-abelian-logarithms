import Mathlib
namespace Q484.MixedSlots
theorem threeShiftFiniteSepN7 {G B V L : Type} [AddCommGroup G]
    {E : B → Type} [∀ b, AddCommGroup (E b)]
    (π : ∀ b, G →+ E b) (proj : L → B) (N : ℕ)
    (hit : V → L → G → Prop)
    (ball : ∀ v : V, ∀ l : L, AddSubgroup (E (proj l)))
    (center : ∀ v : V, ∀ l : L, E (proj l))
    (inside : ∀ v l y, hit v l y → π (proj l) y - center v l ∈ ball v l)
    {K : V → Type} [∀ v, NormedField (K v)]
    (T : ∀ v : V, ∀ l : L, E (proj l) → K v)
    (origin : ∀ v l, T v l 0 = 0)
    (faith : ∀ v l x, x ∈ ball v l → T v l x = 0 → x = 0)
    (small : ∀ v l x, x ∈ ball v l → ‖T v l x‖ < ‖(N : K v)‖)
    (quad : ∀ v l x, x ∈ ball v l →
      ‖T v l (N • x) - (N : K v) * T v l x‖ ≤ ‖T v l x‖ ^ 2) :
    ∀ v l y z, hit v l y → hit v l z →
      N • (π (proj l) y - π (proj l) z) = 0 → π (proj l) y = π (proj l) z := by
  intro v l y z hy hz kill
  have mem := (ball v l).sub_mem (inside v l y hy) (inside v l z hz)
  rw [sub_sub_sub_cancel_right] at mem
  apply sub_eq_zero.mp
  apply faith v l _ mem
  by_contra h
  have hq := quad v l _ mem
  rw [kill,origin,zero_sub,norm_neg,norm_mul,pow_two] at hq
  exact (not_lt_of_ge hq) (mul_lt_mul_of_pos_right (small v l _ mem) (norm_pos_iff.mpr h))
#print axioms threeShiftFiniteSepN7
end Q484.MixedSlots
