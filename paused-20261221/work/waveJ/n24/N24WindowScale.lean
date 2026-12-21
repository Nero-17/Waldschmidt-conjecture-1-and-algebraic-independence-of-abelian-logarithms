import Q484.JointCrystal.CurveFullWindow
import Q484.Height.CofiniteCast

namespace Q484.JointCrystal
open Filter

/-- One tail works for both the signed scale and the commutator,
and for the given cofinite condition on the two Galois actions. -/
theorem curve_window_pair_scale {S : ℕ → Finset ℕ} {y : ℕ → ℕ}
    (hy : Tendsto y atTop atTop) (lower : ∀ᶠ r in atTop, ∀ p ∈ S r, y r ≤ p)
    (a : ℤ) (ha : a ≠ 0) {P : Nat.Primes → Prop}
    (actions : ∀ᶠ l in cofinite, P l) :
    ∀ᶠ r in atTop, ∀ l : Nat.Primes, l.val ∈ S r →
      P l ∧ (a : ZMod l.val) ≠ 0 ∧ (2 : ZMod l.val) ≠ 0 := by
  classical
  have allGood : ∀ᶠ l : Nat.Primes in cofinite,
      P l ∧ (a : ZMod l.val) ≠ 0 ∧ (2 : ZMod l.val) ≠ 0 := by
    filter_upwards [actions, Q484.Height.cofinite_cast a ha,
      Q484.Height.cofinite_cast 2 (by decide)] with l h h₁ h₂
    exact ⟨h, h₁, by simpa using h₂⟩
  have bad : {l : Nat.Primes | ¬ (P l ∧ (a : ZMod l.val) ≠ 0 ∧
      (2 : ZMod l.val) ≠ 0)}.Finite := allGood
  filter_upwards [curve_pool_avoids hy lower (bad.toFinset.image Subtype.val)] with r hr
  intro l hl
  by_contra h
  exact Finset.disjoint_left.mp hr hl
    (Finset.mem_image.mpr ⟨l, bad.mem_toFinset.mpr h, rfl⟩)

end Q484.JointCrystal
