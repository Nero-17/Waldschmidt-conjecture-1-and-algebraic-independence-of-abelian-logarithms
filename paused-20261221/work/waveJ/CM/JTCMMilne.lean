import Mathlib

namespace Q484.JointCrystal

/- Q484, lines 1972–1998. The ordinary chart applies only when both
intermediate sums and the final sum avoid the rigidified origin. -/
theorem nonzero_chart_cocycle {I F B G : Type*} [Field F]
    [AddCommGroup B] [AddCommGroup G]
    (chart : B → (I → Fˣ) → G) (c : B → B → I → Fˣ)
    (inj : ∀ b, b ≠ 0 → Function.Injective (chart b))
    (law : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
      ∀ t u, chart a t + chart b u = chart (a + b) (t * u * c a b))
    (a b d : B) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hab : a + b ≠ 0) (hbd : b + d ≠ 0)
    (h : a + b + d ≠ 0) (i : I) :
    c a b i * c (a + b) d i = c b d i * c a (b + d) i := by
  have h' : a + (b + d) ≠ 0 := by rwa [← add_assoc]
  have e := add_assoc (chart a 1) (chart b 1) (chart d 1)
  rw [law a b ha hb hab, law (a + b) d hab hd h,
      law b d hb hd hbd, law a (b + d) ha hbd h',
      ← add_assoc a b d] at e
  simp only [one_mul, mul_one] at e
  exact congrFun (inj _ h e) i

/-- Three verified addition identities determine the fourth by the cocycle law. -/
theorem nonzero_chart_fourth_edge {I F B : Type*} [Field F] [AddCommGroup B]
    (c : B → B → I → Fˣ) (H : B → I → Fˣ) (a b d : B)
    (cocycle : ∀ i, c a b i * c (a + b) d i = c b d i * c a (b + d) i)
    (hab : H (a + b) = H a * H b * c a b)
    (hbd : H (b + d) = H b * H d * c b d)
    (had : H (a + (b + d)) = H a * H (b + d) * c a (b + d)) :
    H (a + b + d) = H (a + b) * H d * c (a + b) d := by
  rw [add_assoc a b d, had, hbd, hab]
  funext i
  simp only [Pi.mul_apply]
  calc
    _ = H a i * H b i * H d i * (c b d i * c a (b + d) i) := by ac_rfl
    _ = _ := by rw [← cocycle i]; ac_rfl

theorem nonzero_chart_cancel_unit {I F B : Type*} [Field F] [AddCommGroup B]
    (c : B → B → I → Fˣ) (a b d : B)
    (cocycle : ∀ i, c a b i * c (a + b) d i = c b d i * c a (b + d) i)
    (i : I) :
    c (a + b) d i = (c a b i)⁻¹ * (c b d i * c a (b + d) i) := by
  rw [← cocycle i, inv_mul_cancel_left]

end Q484.JointCrystal
