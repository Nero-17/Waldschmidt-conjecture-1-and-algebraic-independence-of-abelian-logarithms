import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Q484.Crystal
open Module

/-- The first de Rham vector lies on the specified Hodge line.
The same matrix expresses every operator of the family in the adapted basis. -/
theorem n30HodgeFrame {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]
    (k : Subfield K) (B D : Basis (Fin 2) K V) (H : Submodule K V)
    (u : Fin 2 → k) (adapted : D 0 ∈ H)
    (definedOver : H = Submodule.span K {∑ i, (u i : K) • B i})
    (act : A → V →ₗ[K] V) :
    let P := LinearMap.toMatrix D B LinearMap.id
    IsUnit P.det ∧ P⁻¹ = LinearMap.toMatrix B D LinearMap.id ∧
      (∃ t : K, t ≠ 0 ∧ ∀ i, P i 0 = t * (u i : K)) ∧
      ∀ a, LinearMap.toMatrix D D (act a) =
        P⁻¹ * LinearMap.toMatrix B B (act a) * P := by
  intro P
  have left : LinearMap.toMatrix B D LinearMap.id * P = 1 := by
    unfold P
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  have invP : P⁻¹ = LinearMap.toMatrix B D LinearMap.id := Matrix.inv_eq_left_inv left
  refine ⟨Matrix.isUnit_det_of_left_inverse left,invP,?_,?_⟩
  · let v := fun i => (u i : K)
    have mem : D 0 ∈ Submodule.span K {B.equivFun.symm v} := by
      rw [B.equivFun_symm_apply]
      unfold v
      rw [← definedOver]
      exact adapted
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
    have nt : t ≠ 0 := by
      intro h
      rw [h,zero_smul] at ht
      exact D.ne_zero 0 ht.symm
    have col : B.equivFun (D 0) = t • v := by
      rw [← ht,map_smul,LinearEquiv.apply_symm_apply]
    refine ⟨t,nt,?_⟩
    intro i
    unfold P
    rw [LinearMap.toMatrix_apply,LinearMap.id_apply]
    exact congrFun col i
  · intro a
    rw [invP]
    unfold P
    rw [← LinearMap.toMatrix_comp,LinearMap.id_comp,
      ← LinearMap.toMatrix_comp,LinearMap.comp_id]

#print axioms n30HodgeFrame
end Q484.Crystal
