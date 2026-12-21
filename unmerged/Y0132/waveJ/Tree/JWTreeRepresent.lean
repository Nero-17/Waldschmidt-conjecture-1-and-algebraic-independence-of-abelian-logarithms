import JQTreeDescent
import JTreeDivision

namespace Q484.JTreeDescent

variable {k F C : Type} {R : Type*} [Field k] [Field F] [Field C]
  [Algebra k F] [Algebra k C] [Algebra F C] [IsScalarTower k F C]
  [IsAlgClosed F] [CommRing R] [Algebra k R] [Module.Finite k R]

theorem finite_tower_values (f : R →ₐ[k] C) (x : R) :
    ∃ a : F, algebraMap F C a = f x := by
  have hk : IsIntegral k (f x) :=
    (Algebra.IsIntegral.isIntegral (R := k) x).map f
  have h : IsIntegral F (f x) := by
    first | exact hk.tower_top | exact hk.tower_top F | exact IsIntegral.tower_top F hk
  have hi := minpoly.irreducible h
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (minpoly F (f x)) (by
    first | exact (minpoly.degree_pos h).ne' | exact (minpoly.natDegree_pos h).ne')
  have hz : Polynomial.aeval a (minpoly F (f x)) = 0 := by
    simpa [Polynomial.IsRoot] using ha
  have he : minpoly F (f x) = minpoly F a := by
    first
    | exact minpoly.eq_of_irreducible_of_monic hi hz (minpoly.monic h)
    | exact (minpoly.eq_of_irreducible_of_monic hi hz (minpoly.monic h)).symm
  have hx := minpoly.aeval F (f x)
  rw [he] at hx
  have hm : minpoly F a = Polynomial.X - Polynomial.C a := by
    change minpoly F (algebraMap F F a) = _
    rw [minpoly.eq_X_sub_C]
  rw [hm] at hx
  exact ⟨a, (sub_eq_zero.mp (by simpa using hx : f x - algebraMap F C a = 0)).symm⟩

theorem finite_tower_descent (f : R →ₐ[k] C) :
    ∃ g : R →ₐ[k] F, ∀ x, algebraMap F C (g x) = f x := by
  choose g hg using finite_tower_values (F := F) f
  have inj := (algebraMap F C).injective
  refine ⟨{
    toFun := g
    map_zero' := inj (by rw [hg, map_zero, map_zero])
    map_one' := inj (by rw [hg, map_one, map_one])
    map_add' := fun x y => inj (by rw [hg, map_add, map_add, hg, hg])
    map_mul' := fun x y => inj (by rw [hg, map_mul, map_mul, hg, hg])
    commutes' := fun a => inj (by
      rw [hg, f.commutes, IsScalarTower.algebraMap_apply k F C a])
  }, hg⟩

open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem represented_two_descent (B : AbelianVariety k)
    (points : {y : B.pointsOver F // (2 : ℕ) • y = 0} ≃ (R →ₐ[k] F))
    (complexPoints : {z : B.pointsOver C // (2 : ℕ) • z = 0} ≃ (R →ₐ[k] C))
    (branch : ∃ z : B.pointsOver C, z ≠ 0 ∧ (2 : ℕ) • z = 0) :
    ∃ y : B.pointsOver F, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  obtain ⟨z, hz, ht⟩ := branch
  obtain ⟨f, hf⟩ := finite_tower_descent (F := F) (complexPoints ⟨z, ht⟩)
  obtain ⟨g, hg⟩ := finite_tower_descent (F := F) (complexPoints ⟨0, smul_zero _⟩)
  by_contra h
  have zero (v : R →ₐ[k] F) : (points.symm v).val = 0 := by
    by_contra hv
    exact h ⟨_, hv, (points.symm v).property⟩
  have eq : f = g := points.symm.injective (Subtype.ext ((zero f).trans (zero g).symm))
  have same : complexPoints ⟨z, ht⟩ = complexPoints ⟨0, smul_zero _⟩ := by
    ext x
    exact (hf x).symm.trans (by rw [eq, hg])
  exact hz (congrArg Subtype.val (complexPoints.injective same))

end Q484.JTreeDescent
