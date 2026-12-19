import Mathlib

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe v u
variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {G B : D} [GrpObj B]

/-- A commutative associative product on the punctured fibres only needs
division. The identity and inverse morphisms are then forced. -/
theorem picTotalGroup (π : G ⟶ B) (a : 𝟙_ D ⟶ G)
    (p : ∀ X : D, (X ⟶ G) → (X ⟶ G) → (X ⟶ G))
    (nat : ∀ {X Y : D} (f : Y ⟶ X) (x y : X ⟶ G),
      f ≫ p X x y = p Y (f ≫ x) (f ≫ y))
    (base : ∀ X (x y : X ⟶ G), p X x y ≫ π = (x ≫ π) * (y ≫ π))
    (comm : ∀ X (x y : X ⟶ G), p X x y = p X y x)
    (assoc : ∀ X (x y z : X ⟶ G), p X (p X x y) z = p X x (p X y z))
    (div : ∀ X (x : X ⟶ G), Function.Bijective (p X x)) :
    ∃ (_ : GrpObj G) (_ : IsCommMonObj G), IsMonHom π ∧
      ∀ X (x y : X ⟶ G), x * y = p X x y := by
  obtain ⟨e,he⟩ := (div _ a).2 a
  have left {X : D} (f : X ⟶ 𝟙_ D) (x : X ⟶ G) : p X (f ≫ e) x = x := by
    apply (div X (f ≫ a)).1
    rw [← assoc, ← nat, he]
  have right {X : D} (f : X ⟶ 𝟙_ D) (x : X ⟶ G) : p X x (f ≫ e) = x :=
    (comm X _ _).trans (left f x)
  obtain ⟨i,hi⟩ := (div G (𝟙 G)).2 (toUnit G ≫ e)
  let m := p (G ⊗ G) (fst G G) (snd G G)
  have act {X : D} (f : X ⟶ G ⊗ G) :
      f ≫ m = p X (f ≫ fst G G) (f ≫ snd G G) := nat f _ _
  letI : GrpObj G := {
    one := e
    mul := m
    inv := i
    one_mul := by rw [act]; simp [leftUnitor_hom, left]
    mul_one := by rw [act]; simp [rightUnitor_hom, right]
    mul_assoc := by
      rw [act, ← Category.assoc, act]
      simp [act, nat, assoc, associator_hom]
    left_inv := by rw [act]; simpa using (comm G i (𝟙 G)).trans hi
    right_inv := by rw [act]; simpa using hi }
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · constructor
    change (β_ G G).hom ≫ m = m
    rw [act]
    simpa [m] using comm _ (snd G G) (fst G G)
  · constructor
    · change e ≫ π = _
      rw [MonObj.one_eq_one]
      apply mul_left_cancel (a := a ≫ π)
      rw [← base, he, mul_one]
    · change m ≫ π = _
      rw [MonObj.mul_eq_mul, MonObj.comp_mul]
      exact (base _ _ _).trans (by simp)
  · intro X x y
    change lift x y ≫ m = _
    rw [act, lift_fst, lift_snd]

#print axioms picTotalGroup
end Q484.HeightFull
