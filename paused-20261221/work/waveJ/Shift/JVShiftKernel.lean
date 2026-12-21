import Mathlib
namespace JTShiftGeom
variable {X Y Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Y]

theorem fiber_card (e : X ≃ Y × Z) (b : Finset Y) :
    (Finset.univ.filter fun x => (e x).1 ∈ b).card =
      b.card * Fintype.card Z := by
  classical
  rw [← Finset.card_univ (α := Z), ← Finset.card_product]
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩
  · intro x _ y _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      e.apply_symm_apply y⟩
    rw [e.apply_symm_apply]
    exact (Finset.mem_product.mp hy).1

theorem fiber_bound [Fintype Y] (e : X ≃ Y × Z) (b : Finset Y)
    (N C : ℕ) (h : b.card * N^2 ≤ C * Fintype.card Y) :
    (Finset.univ.filter fun x => (e x).1 ∈ b).card * N^2 ≤
      C * Fintype.card X := by
  rw [fiber_card, Fintype.card_congr e, Fintype.card_prod]
  calc
    _ = b.card * N^2 * Fintype.card Z := by ring
    _ ≤ C * Fintype.card Y * Fintype.card Z := Nat.mul_le_mul_right _ h
    _ = _ := by ring
end JTShiftGeom

namespace Q484.JTShiftTranslate
variable {H G : Type*} [AddGroup H] [AddGroup G]

def solutionEquivKer (f : H →+ G) (a b : G) (x₀ : H)
    (hx₀ : f x₀ + a = b) :
    {x : H // f x + a = b} ≃ ↥f.ker where
  toFun x := ⟨x.val - x₀, by
    change f (x.val - x₀) = 0
    rw [map_sub, sub_eq_zero]
    exact add_right_cancel (x.property.trans hx₀.symm)⟩
  invFun k := ⟨k.val + x₀, by
    have hk : f k.val = 0 := k.property
    rw [map_add, hk, zero_add, hx₀]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val x₀)
  right_inv k := Subtype.ext (add_sub_cancel_right k.val x₀)

theorem solution_card (f : H →+ G) (hf : Function.Surjective f) (a b : G) :
    Nat.card {x : H // f x + a = b} = Nat.card ↥f.ker := by
  obtain ⟨x₀, hx₀⟩ := hf (b - a)
  apply Nat.card_congr
  exact solutionEquivKer f a b x₀ (by rw [hx₀, sub_add_cancel])
end Q484.JTShiftTranslate

namespace JTShiftRare
theorem bad_tuple_count {G : Type*} [Fintype G] [DecidableEq G]
    (B : Finset G) (k : ℕ) :
    Fintype.card {x : Fin k → G // ∀ i, x i ∈ B} = B.card ^ k := by
  classical
  let e : {x : Fin k → G // ∀ i, x i ∈ B} ≃ (Fin k → ↥B) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun x => by
        apply Subtype.ext
        rfl
      right_inv := fun x => by
        funext i
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem bad_tuple_ratio {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (B : Finset G) (k : ℕ) (p : ℝ)
    (h : (B.card : ℝ) / Fintype.card G ≤ p) :
    (Fintype.card {x : Fin k → G // ∀ i, x i ∈ B} : ℝ) /
      Fintype.card (Fin k → G) ≤ p ^ k := by
  classical
  rw [bad_tuple_count, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_pow, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) h k
end JTShiftRare
