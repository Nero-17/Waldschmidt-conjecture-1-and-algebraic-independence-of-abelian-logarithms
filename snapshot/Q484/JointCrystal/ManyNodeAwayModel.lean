import Q484.JointCrystal.ManyNodeAwayBlock
namespace Q484.JointCrystal
def ManyNodeAwayModel (N : ℕ) [NeZero N] {B : Type} [AddCommGroup B] (X : B → ℝ) (R : ℝ) : Prop :=
  ∀ (base : B) (pt : (Fin 2 → ZMod N) → B), Function.Injective pt →
    (∀ x, N • pt x = N • base) → ∀ D : Finset B,
    ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ D.card ∧
      ∀ x ∉ bad, ∀ w ∈ D, pt x - w ≠ 0 ∧ X (pt x - w) ≤ R
end Q484.JointCrystal
