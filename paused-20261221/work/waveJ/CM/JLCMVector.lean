import JKFullLabels

namespace Q484.JointCrystal

variable (F : Type*) [Field F] [CharZero F]
    {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]

include F onto in
theorem vector_extension_divisible
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun g : G => n • g)) :
    ∀ n : ℕ, 0 < n → Function.Surjective (fun v : V => n • v) := by
  intro n hn x
  obtain ⟨q, hq⟩ := div n hn (p x)
  obtain ⟨y, ⟨_, hy⟩, _⟩ := unique_vector_division_lift F p onto n hn x q hq
  exact ⟨y, hy⟩

include F onto in
theorem vector_division_with_labels
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun g : G => n • g))
    (n : ℕ) (hn : 0 < n) (x : V) :
    ∃ y : V, n • y = x ∧
      ∃ labels : {z : V // n • z = x} ≃ {g : G // n • g = 0},
        ∀ z, (labels z).val = p (z.val - y) := by
  obtain ⟨y, hy⟩ := vector_extension_divisible F p onto div n hn x
  change n • y = x at hy
  let translate : {z : V // n • z = x} ≃ {v : V // n • v = 0} :=
    { toFun := fun z => ⟨z.val - y, by rw [smul_sub, z.property, hy, sub_self]⟩
      invFun := fun v => ⟨v.val + y, by rw [smul_add, v.property, zero_add, hy]⟩
      left_inv := fun z => Subtype.ext (sub_add_cancel z.val y)
      right_inv := fun v => Subtype.ext (add_sub_cancel_right v.val y) }
  exact ⟨y, hy, translate.trans (vectorTorsionEquiv F p onto n hn), fun _ => rfl⟩

end Q484.JointCrystal
