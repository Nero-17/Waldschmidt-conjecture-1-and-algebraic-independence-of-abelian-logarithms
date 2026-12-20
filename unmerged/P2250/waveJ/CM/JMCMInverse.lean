import Q484.Height.WeierstrassAdele

namespace Q484.JointCrystal

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem cm_add_or_exception (f : A → B) (zero : f 0 = 0)
    (partial_add : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → f (x+y) = f x + f y) :
    (∀ x y, f (x+y) = f x + f y) ∨
      ∃ a, a ≠ 0 ∧ (∀ x, x = 0 ∨ x = a) ∧ f a + f a ≠ 0 := by
  classical
  by_cases all : ∀ x y, f (x+y) = f x + f y
  · exact Or.inl all
  right
  push_neg at all
  obtain ⟨x, y, bad⟩ := all
  have hx : x ≠ 0 := by
    intro h
    exact bad (by rw [h, zero_add, zero, zero_add])
  have hy : y ≠ 0 := by
    intro h
    exact bad (by rw [h, add_zero, zero, add_zero])
  have hxy : x + y = 0 := by
    by_contra h
    exact bad (partial_add x y hx hy h)
  have small : ∀ z : A, z = 0 ∨ z = y := by
    intro z
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    by_contra hzy
    have hsum : x + z ≠ 0 := fun h => hzy (add_left_cancel (h.trans hxy.symm))
    have back : y + (x + z) = z := by rw [← add_assoc, add_comm y x, hxy, zero_add]
    have h := partial_add y (x+z) hy hsum (by rw [back]; exact hz)
    rw [back, partial_add x z hx hz hsum, ← add_assoc, add_comm (f y) (f x)] at h
    apply bad
    rw [hxy, zero]
    exact add_right_cancel ((zero_add (f z)).trans h)
  refine ⟨y, hy, small, ?_⟩
  intro h
  apply bad
  rw [hxy, zero, (small x).resolve_left hx, h]

theorem cm_add_of_three (f : A → B) (zero : f 0 = 0)
    (partial_add : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → f (x+y) = f x + f y)
    {u v : A} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∀ x y, f (x+y) = f x + f y := by
  rcases cm_add_or_exception f zero partial_add with h | ⟨a, _, small, _⟩
  · exact h
  · exact (huv (((small u).resolve_left hu).trans ((small v).resolve_left hv).symm)).elim

theorem cm_add_on_torsion (n : ℕ) (f : A → B) (zero : f 0 = 0)
    (partial_add : ∀ x y, n • x = 0 → n • y = 0 →
      x ≠ 0 → y ≠ 0 → x+y ≠ 0 → f (x+y) = f x + f y)
    (aux : ∀ x : A, n • x = 0 → x ≠ 0 →
      ∃ y : A, n • y = 0 ∧ y ≠ 0 ∧ y ≠ x ∧ y ≠ -x)
    (x y : A) (tx : n • x = 0) (ty : n • y = 0) :
    f (x+y) = f x + f y := by
  by_cases hx : x = 0
  · rw [hx, zero_add, zero, zero_add]
  by_cases hy : y = 0
  · rw [hy, add_zero, zero, add_zero]
  by_cases hxy : x + y = 0
  · obtain ⟨z, tz, hz, hzy, _⟩ := aux y ty hy
    have hsum : x + z ≠ 0 := fun h => hzy (add_left_cancel (h.trans hxy.symm))
    have back : y + (x + z) = z := by rw [← add_assoc, add_comm y x, hxy, zero_add]
    have h := partial_add y (x+z) ty (by rw [smul_add, tx, tz, zero_add])
      hy hsum (by rw [back]; exact hz)
    rw [back, partial_add x z tx tz hx hz hsum, ← add_assoc, add_comm (f y) (f x)] at h
    rw [hxy, zero]
    exact add_right_cancel ((zero_add (f z)).trans h)
  · exact partial_add x y tx ty hx hy hxy

end Q484.JointCrystal
