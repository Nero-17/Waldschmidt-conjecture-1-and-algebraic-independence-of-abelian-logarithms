import Q484.JointCrystal.Entry75Action
namespace Q484.JointCrystal
open Module
variable {K F M N : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N}
    {e : M ≃ₗ[K] N} {f : M →ₗ[K] M} {v : N →ₗ[K] N}
    {A : Matrix (Fin 2) (Fin 2) F}
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

theorem entry75RowAction (action : CurveAction r s e f v A.transpose)
    (Bp : Matrix (Fin 2) (Fin 2) K) (hb : Bp = (L).transpose) :
    (T).transpose = Bp⁻¹ * A.map (algebraMap F K) * Bp ∧ Bp.det = 1 := by
  obtain ⟨inter,d,_⟩ := action.spec
  have db : Bp.det = 1 := by rw [hb,Matrix.det_transpose,d]
  have unit : IsUnit Bp.det := by rw [db]; exact isUnit_one
  have h := congrArg Matrix.transpose inter
  rw [Matrix.transpose_mul,Matrix.transpose_mul,← hb] at h
  change Bp * (T).transpose = A.map (algebraMap F K) * Bp at h
  refine ⟨?_,db⟩
  rw [mul_assoc,← h,← mul_assoc,Matrix.nonsing_inv_mul _ unit,one_mul]

#print axioms entry75RowAction
end Q484.JointCrystal
