import Mathlib

namespace Q484.JointCrystal
open Module

variable {K F M N : Type*} [Field K] [CharZero K] [Field F] [Algebra F K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

structure CurveAction (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (A : Matrix (Fin 2) (Fin 2) F) where
  crystal : Type
  reference : M → crystal
  target : N → crystal
  injective : Function.Injective target
  action : crystal → crystal
  compare : ∀ x, target (e x) = reference x
  ref_action : ∀ x, reference (f x) = action (reference x)
  target_action : ∀ y, target (v y) = action (target y)
  columns : ∀ j, f (r j) = ∑ i, algebraMap F K (A i j) • r i
  cup : N →ₗ[K] N →ₗ[K] K
  alt : ∀ x, cup x x = 0
  norm_target : cup (s 0) (s 1) = 1
  norm_ref : cup (e (r 0)) (e (r 1)) = 1
set_option maxHeartbeats 1200000

theorem CurveAction.realize {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N}
    {e : M ≃ₗ[K] N} {f : M →ₗ[K] M} {v : N →ₗ[K] N}
    {A : Matrix (Fin 2) (Fin 2) F}
    (h : CurveAction r s e f v A) :
    (∀ x, v (e x) = e (f x)) ∧
    LinearMap.toMatrix r r f = A.map (algebraMap F K) ∧
    (LinearMap.toMatrix r s e.toLinearMap).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply h.injective
    rw [h.target_action, h.compare, h.compare, h.ref_action]
  · ext i j
    simp only [LinearMap.toMatrix_apply, h.columns, map_sum, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, Matrix.map_apply]
    simp
  · have skew : h.cup (s 1) (s 0) = -1 := by
      have z := h.alt (s 0 + s 1)
      simp only [map_add, LinearMap.add_apply, h.alt, h.norm_target] at z
      linear_combination z
    have z := h.norm_ref
    rw [← s.sum_repr (e (r 0)), ← s.sum_repr (e (r 1))] at z
    simp only [Fin.sum_univ_two, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, h.alt, h.norm_target, skew] at z
    simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
    linear_combination z

variable {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N}
    {e : M ≃ₗ[K] N} {f : M →ₗ[K] M} {v : N →ₗ[K] N}
    {A : Matrix (Fin 2) (Fin 2) F}

local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

theorem CurveAction.spec (h : CurveAction r s e f v A) :
    T * L = L * A.map (algebraMap F K) ∧ (L).det = 1 ∧
    (T).trace = algebraMap F K A.trace ∧ (T).det = algebraMap F K A.det := by
  obtain ⟨comm, cols, d⟩ := h.realize
  have eq : v.comp e.toLinearMap = e.toLinearMap.comp f := LinearMap.ext comm
  have intertwine : T * L = L * A.map (algebraMap F K) := by
    rw [← cols, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, eq]
  have unit : IsUnit (L).det := by rw [d]; exact isUnit_one
  have conj := congrArg (fun X => X * L⁻¹) intertwine
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unit, Matrix.mul_one] at conj
  refine ⟨intertwine, d, ?_, ?_⟩
  · rw [conj, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ unit,
      Matrix.mul_one]
    simp [Matrix.trace_fin_two]
  · have det := congrArg Matrix.det intertwine
    simp only [Matrix.det_mul, d, one_mul, mul_one] at det
    rw [det]
    simp [Matrix.det_fin_two]

theorem CurveAction.conjugate (h : CurveAction r s e f v A) :
    (L⁻¹).det = 1 ∧ T = (L⁻¹)⁻¹ * A.map (algebraMap F K) * L⁻¹ := by
  obtain ⟨eq,d,_⟩ := h.spec
  have unit : IsUnit (L).det := by rw [d]; exact isUnit_one
  constructor
  · rw [Matrix.det_nonsing_inv, d, Ring.inverse_one]
  · rw [Matrix.nonsing_inv_nonsing_inv _ unit, ← eq, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ unit, Matrix.mul_one]

#print axioms CurveAction.spec
#print axioms CurveAction.conjugate
end Q484.JointCrystal


