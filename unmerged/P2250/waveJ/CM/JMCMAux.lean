import JMCMInverse
import JKSection

namespace Q484.JointCrystal

theorem cm_add_of_square_labels {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    (n : ℕ) (hn : 2 ≤ n) (label : A ≃ (ZMod n × ZMod n))
    (f : A → G) (zero : f 0 = 0)
    (regular : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → f (x+y) = f x + f y) :
    ∀ x y, f (x+y) = f x + f y := by
  classical
  rcases cm_add_or_exception f zero regular with h | ⟨a, _, small, _⟩
  · exact h
  letI : NeZero n := ⟨by omega⟩
  letI : Fintype A := Fintype.ofEquiv _ label.symm
  have large : 4 ≤ Fintype.card A := by
    rw [Fintype.card_congr label, Fintype.card_prod, ZMod.card]
    exact Nat.mul_le_mul hn hn
  let code : A → Bool := fun x => if x = 0 then true else false
  have hi : Function.Injective code := by
    intro x y h
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact hx.trans hy.symm
      · simp [code, hx, hy] at h
    · by_cases hy : y = 0
      · simp [code, hx, hy] at h
      · exact ((small x).resolve_left hx).trans ((small y).resolve_left hy).symm
  have h := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_bool] at h
  omega

end Q484.JointCrystal
