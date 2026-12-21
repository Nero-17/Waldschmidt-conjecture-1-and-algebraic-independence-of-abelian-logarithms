import Mathlib
namespace Q484.JTreeDescent
variable {k R C : Type*}
  [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
  [Module.Finite k R] [Field C] [Algebra k C]

theorem finite_point_values (f : R →ₐ[k] C) (x : R) :
    ∃ a : k, algebraMap k C a = f x := by
  have h : IsIntegral k (f x) :=
    (Algebra.IsIntegral.isIntegral (R := k) x).map f
  have hi := minpoly.irreducible h
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (minpoly k (f x)) (by
    first | exact (minpoly.degree_pos h).ne' | exact (minpoly.natDegree_pos h).ne')
  have hz : Polynomial.aeval a (minpoly k (f x)) = 0 := by
    simpa [Polynomial.IsRoot] using ha
  have he : minpoly k (f x) = minpoly k a := by
    first
    | exact minpoly.eq_of_irreducible_of_monic hi hz (minpoly.monic h)
    | exact (minpoly.eq_of_irreducible_of_monic hi hz (minpoly.monic h)).symm
  have hx := minpoly.aeval k (f x)
  rw [he] at hx
  have hm : minpoly k a = Polynomial.X - Polynomial.C a := by
    change minpoly k (algebraMap k k a) = _
    rw [minpoly.eq_X_sub_C]
  rw [hm] at hx
  refine ⟨a, ?_⟩
  exact (sub_eq_zero.mp (by simpa using hx : f x - algebraMap k C a = 0)).symm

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
