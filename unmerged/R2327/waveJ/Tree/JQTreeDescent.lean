import Mathlib
namespace Q484.JTreeDescent
variable {k R C : Type*}
  [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
  [Module.Finite k R] [Field C] [Algebra k C]

theorem finite_point_values (f : R →ₐ[k] C) (x : R) :
    ∃ a : k, algebraMap k C a = f x := by
  have h : IsIntegral k (f x) :=
    (Algebra.IsIntegral.isIntegral (R := k) x).map f
  exact IsAlgClosed.exists_eq_algebraMap_of_isIntegral h

theorem finite_point_descent (f : R →ₐ[k] C) :
    ∃ g : R →ₐ[k] k, ∀ x, algebraMap k C (g x) = f x := by
  choose g hg using finite_point_values f
  have inj := (algebraMap k C).injective
  refine ⟨{
    toFun := g
    map_zero' := inj (by rw [hg, map_zero, map_zero])
    map_one' := inj (by rw [hg, map_one, map_one])
    map_add' := fun x y => inj (by rw [hg, map_add, map_add, hg, hg])
    map_mul' := fun x y => inj (by rw [hg, map_mul, map_mul, hg, hg])
    commutes' := fun a => inj (by simp [hg])
  }, hg⟩

theorem finite_point_descent_ne (f : R →ₐ[k] C)
    (origin : R →ₐ[k] k)
    (hne : ∃ x, f x ≠ algebraMap k C (origin x)) :
    ∃ g : R →ₐ[k] k, g ≠ origin ∧
      ∀ x, algebraMap k C (g x) = f x := by
  obtain ⟨g, hg⟩ := finite_point_descent f
  refine ⟨g, ?_, hg⟩
  intro he
  obtain ⟨x, hx⟩ := hne
  exact hx ((hg x).symm.trans (by rw [he]))
end Q484.JTreeDescent
