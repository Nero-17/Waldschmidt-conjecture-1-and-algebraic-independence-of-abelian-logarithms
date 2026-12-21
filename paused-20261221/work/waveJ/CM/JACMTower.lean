import Mathlib

namespace Q484.JACMTower

variable {N : ℕ} {A T : Type*}
    [AddCommGroup A] [Module (ZMod N) A]
    [AddCommGroup T] [Module (ZMod N) T]

def changeDivision (shift : A →ₗ[ZMod N] T) :
    (A × T) ≃ₗ[ZMod N] (A × T) where
  toFun x := (x.1, x.2 + shift x.1)
  invFun x := (x.1, x.2 - shift x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · change x.2 + y.2 + shift (x.1 + y.1) =
        (x.2 + shift x.1) + (y.2 + shift y.1)
      rw [map_add]
      abel
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · change c • x.2 + shift (c • x.1) = c • (x.2 + shift x.1)
      rw [map_smul, smul_add]

theorem changeDivision_inverse (shift : A →ₗ[ZMod N] T) (a : A) (t : T) :
    (changeDivision shift).symm (a, t) = (a, t - shift a) := rfl

theorem changeDivision_zero_row (shift : A →ₗ[ZMod N] T) (t : T) :
    changeDivision shift (0, t) = (0, t) := by
  change ((0 : A), t + shift 0) = (0, t)
  rw [map_zero, add_zero]

theorem changeDivision_zero_label_iff (shift : A →ₗ[ZMod N] T) (a : A) (t : T) :
    (changeDivision shift (a, t)).2 = 0 ↔ t = -shift a := by
  change t + shift a = 0 ↔ t = -shift a
  exact add_eq_zero_iff_eq_neg

theorem changeDivision_zero_fiber (shift : A →ₗ[ZMod N] T) (a : A) :
    ∃! t : T, (changeDivision shift (a, t)).2 = 0 := by
  refine ⟨-shift a, (changeDivision_zero_label_iff shift a _).2 rfl, ?_⟩
  intro t ht
  exact (changeDivision_zero_label_iff shift a t).1 ht

end Q484.JACMTower
