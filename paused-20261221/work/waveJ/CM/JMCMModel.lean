import JMCMAux

namespace Q484.JointCrystal

/-- On the common output chart the two coordinates have the same
cleared numerator. A unit numerator forces the denominator to be
nonzero. The square labels then recover the inverse pairs as well. -/
theorem cm_add_of_unit_chart_graph {A G F : Type*}
    [AddCommGroup A] [AddCommGroup G] [Field F]
    (n : ℕ) (hn : 2 ≤ n) (label : A ≃ (ZMod n × ZMod n))
    (f : A → G) (zero : f 0 = 0)
    (graph : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      ∃ (coord : G → F) (den : F) (num : Fˣ),
        (coord (f (x+y)) = coord (f x + f y) → f (x+y) = f x + f y) ∧
        den * coord (f (x+y)) = (num : F) ∧
        den * coord (f x + f y) = (num : F)) :
    ∀ x y, f (x+y) = f x + f y := by
  apply cm_add_of_square_labels n hn label f zero
  intro x y hx hy hxy
  obtain ⟨coord, den, num, sep, h₁, h₂⟩ := graph x y hx hy hxy
  have hd : den ≠ 0 := by
    intro h
    apply num.ne_zero
    rw [← h₁, h, zero_mul]
  exact sep (mul_left_cancel₀ hd (h₁.trans h₂.symm))

end Q484.JointCrystal
