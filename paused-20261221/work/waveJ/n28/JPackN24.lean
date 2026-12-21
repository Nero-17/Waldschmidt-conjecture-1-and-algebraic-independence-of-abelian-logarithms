import N24WindowScale

namespace Q484.JointCrystal
open Filter

theorem curve_window_pair_scale_finite {I : Type*} [Finite I]
    {S : ℕ → Finset ℕ} {y : ℕ → ℕ}
    (hy : Tendsto y atTop atTop) (lower : ∀ᶠ r in atTop, ∀ p ∈ S r, y r ≤ p)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0)
    {P : I → Nat.Primes → Prop} (actions : ∀ i, ∀ᶠ l in cofinite, P i l) :
    ∀ᶠ r in atTop, ∀ l : Nat.Primes, l.val ∈ S r →
      ∀ i, P i l ∧ (a i : ZMod l.val) ≠ 0 ∧ (2 : ZMod l.val) ≠ 0 := by
  have h : ∀ᶠ r in atTop, ∀ i, ∀ l : Nat.Primes, l.val ∈ S r →
      P i l ∧ (a i : ZMod l.val) ≠ 0 ∧ (2 : ZMod l.val) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact curve_window_pair_scale hy lower (a i) (ha i) (actions i)
  filter_upwards [h] with r hr
  exact fun l hl i => hr i l hl

end Q484.JointCrystal
