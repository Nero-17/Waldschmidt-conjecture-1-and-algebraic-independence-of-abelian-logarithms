import JQTreeDescent
import JPTreeKernel

namespace Q484.Curve
open Q484.JTreeDescent

theorem half_period_to_geometric_kernel
    {k R C V Y Z : Type*}
    [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [Module.Finite k R] [Field C] [Algebra k C]
    [AddCommGroup V] [AddCommGroup Y] [AddCommGroup Z]
    (q : V →+ Z) (b : V) (period : q ((2 : ℕ) • b) = 0)
    (coord : q.ker →+ ℤ) (primitive : coord ⟨(2 : ℕ) • b, period⟩ = 1)
    (points : {y : Y // (2 : ℕ) • y = 0} ≃ (R →ₐ[k] k))
    (complexPoints : {z : Z // (2 : ℕ) • z = 0} ≃ (R →ₐ[k] C))
    (origin : ∀ x, complexPoints ⟨0, smul_zero _⟩ x =
      algebraMap k C (points ⟨0, smul_zero _⟩ x)) :
    ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  classical
  obtain ⟨hne, htwo⟩ := half_period_nonzero q b period coord primitive
  let f := complexPoints ⟨q b, htwo⟩
  have distinct : ∃ x, f x ≠ algebraMap k C (points ⟨0, smul_zero _⟩ x) := by
    by_contra! h
    have hmap : f = complexPoints ⟨0, smul_zero _⟩ :=
      DFunLike.ext _ _ fun x => (h x).trans (origin x).symm
    exact hne (congrArg Subtype.val (complexPoints.injective hmap))
  obtain ⟨g, hg, _⟩ := finite_point_descent_ne f (points ⟨0, smul_zero _⟩) distinct
  refine ⟨(points.symm g).val, ?_, (points.symm g).property⟩
  intro hz
  have he : points.symm g = ⟨0, smul_zero _⟩ := Subtype.ext hz
  exact hg ((points.apply_symm_apply g).symm.trans (congrArg points he))
end Q484.Curve
