import JQTreeDescent
import JPTreeKernel
namespace Q484.Curve
open Q484.JTreeDescent

theorem lattice_two_point {V Z ι : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Z] (q : V →+ Z) (basis : Module.Basis ι ℤ q.ker)
    (i : ι) : ∃ z : Z, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  classical
  let b : V := (2 : ℚ)⁻¹ • (basis i).val
  have h : (2 : ℕ) • b = (basis i).val := by
    rw [two_nsmul, ← two_smul ℚ, show b = (2 : ℚ)⁻¹ • (basis i).val from rfl,
      smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul]
  have hp : q ((2 : ℕ) • b) = 0 := by rw [h]; exact (basis i).property
  have he : (⟨(2 : ℕ) • b, hp⟩ : q.ker) = basis i := Subtype.ext h
  refine ⟨q b, half_period_nonzero q b hp (basis.coord i).toAddMonoidHom ?_⟩
  rw [he]
  simp

theorem finite_kernel_descent_two {k R C Y Z : Type*}
    [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [Module.Finite k R] [Field C] [Algebra k C]
    [AddCommGroup Y] [AddCommGroup Z]
    (points : {y : Y // (2 : ℕ) • y = 0} ≃ (R →ₐ[k] k))
    (complexPoints : {z : Z // (2 : ℕ) • z = 0} ≃ (R →ₐ[k] C))
    (branch : ∃ z : Z, z ≠ 0 ∧ (2 : ℕ) • z = 0) :
    ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  obtain ⟨z, hz, ht⟩ := branch
  obtain ⟨f, hf⟩ := finite_point_descent (complexPoints ⟨z, ht⟩)
  obtain ⟨g, hg⟩ := finite_point_descent (complexPoints ⟨0, smul_zero _⟩)
  by_contra h
  have zero (v : R →ₐ[k] k) : (points.symm v).val = 0 := by
    by_contra hv
    exact h ⟨_, hv, (points.symm v).property⟩
  have eq : f = g := points.symm.injective (Subtype.ext ((zero f).trans (zero g).symm))
  have same : complexPoints ⟨z, ht⟩ = complexPoints ⟨0, smul_zero _⟩ := by
    ext x
    exact (hf x).symm.trans (by rw [eq, hg])
  exact hz (congrArg Subtype.val (complexPoints.injective same))

theorem lattice_geometric_branch {k R C V Y Z ι : Type*}
    [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [Module.Finite k R] [Field C] [Algebra k C]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup Y] [AddCommGroup Z]
    (q : V →+ Z) (basis : Module.Basis ι ℤ q.ker) (i : ι)
    (points : {y : Y // (2 : ℕ) • y = 0} ≃ (R →ₐ[k] k))
    (complexPoints : {z : Z // (2 : ℕ) • z = 0} ≃ (R →ₐ[k] C)) :
    ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 :=
  finite_kernel_descent_two points complexPoints (lattice_two_point q basis i)
end Q484.Curve
