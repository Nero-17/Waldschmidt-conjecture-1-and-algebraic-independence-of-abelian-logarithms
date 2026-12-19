import Q484.Scales.LogScale

namespace Q484.Mixed

theorem markedChooseAdd (s a b : ℕ) :
    s.choose (a + b) ≤ s.choose a * s.choose b := by
  induction s generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp
    exact Nat.choose_eq_zero_of_lt (by omega)
  | succ s ih =>
    cases a with
    | zero => simp
    | succ a =>
      have hb : s.choose b ≤ (s+1).choose b := by
        cases b with
        | zero => simp
        | succ b => rw [Nat.choose_succ_succ]; exact Nat.le_add_left _ _
      rw [Nat.succ_add, Nat.choose_succ_succ, Nat.choose_succ_succ, add_mul]
      exact add_le_add ((ih a b).trans (Nat.mul_le_mul_left _ hb))
        ((by simpa only [Nat.succ_add] using ih (a+1) b :
          s.choose (a+b+1) ≤ s.choose (a+1) * s.choose b).trans (Nat.mul_le_mul_left _ hb))

theorem markedSampleDouble {r w n s c q : ℕ}
    (h : 3 * (((r + w) * n) * s.choose c) < q^c) :
    3 * (((2*r + 2*w) * n) * s.choose (2*c)) < q^(2*c) := by
  let a := (r+w)*n
  have hd : 2*r + 2*w = 2*(r+w) := by ring
  rw [hd, mul_assoc 2 (r+w), two_mul c, pow_add]
  have h' : 3 * (a * s.choose c) < q^c := h
  have hsq : (3 * (a * s.choose c)) * (3 * (a * s.choose c)) < q^c * q^c :=
    Nat.mul_self_lt_mul_self h'
  change 3 * (2*a * s.choose (c+c)) < _
  refine lt_of_le_of_lt ?_ hsq
  calc
    _ ≤ 3 * (2*a * (s.choose c * s.choose c)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (markedChooseAdd s c c))
    _ = (6*a) * (s.choose c * s.choose c) := by ring
    _ ≤ (9*a^2) * (s.choose c * s.choose c) := by
      apply Nat.mul_le_mul_right
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) a]
    _ = _ := by ring

theorem markedSampleDouble_card {L W : Type} [Fintype W] (recv : Finset L)
    {n s c q : ℕ}
    (h : 3 * (((recv.card + Fintype.card W) * n) * s.choose c) < q^c) :
    3 * (((((Finset.univ : Finset Bool) ×ˢ recv).card + Fintype.card (Bool × W)) * n) *
      s.choose (2*c)) < q^(2*c) := by
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    using markedSampleDouble h

open Filter Q484.Scales

theorem markedSampleDouble_capacity (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, 2*c ≤ ⌈smoothR m ^ 31⌉₊^2 := by
  filter_upwards [smooth_top.eventually (eventually_ge_atTop ((2*c : ℕ) : ℝ)),
    smooth_top.eventually (eventually_ge_atTop 1)] with m hc hr
  have hpow : smoothR m ≤ smoothR m ^ 31 := by
    simpa using pow_le_pow_right₀ hr (show 1 ≤ (31 : ℕ) by decide)
  have h : 2*c ≤ ⌈smoothR m ^ 31⌉₊ := Nat.cast_le.mp ((hc.trans hpow).trans (Nat.le_ceil _))
  exact h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

end Q484.Mixed
