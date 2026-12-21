import Mathlib

namespace Q484.Crystal

theorem transportTaylorPower38 {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (T P : Matrix ι ι K) (ht : IsUnit T) (hp : IsUnit P) (h : ℕ) :
    ((T⁻¹)^h * P)⁻¹ * T * ((T⁻¹)^h * P) = P⁻¹ * T * P := by
  have dt := (Matrix.isUnit_iff_isUnit_det T).mp ht
  have ti := Matrix.nonsing_inv_mul T dt
  have it := Matrix.mul_nonsing_inv T dt
  have hu : IsUnit (T⁻¹) := ⟨⟨T⁻¹,T,ti,it⟩,rfl⟩
  have hc : Commute T (T⁻¹) := it.trans ti.symm
  have cancel := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    ((hu.pow h).mul hp))
  have push : T * ((T⁻¹)^h * P) = ((T⁻¹)^h * P) * (P⁻¹ * T * P) := by
    rw [← mul_assoc, (hc.pow_right h).eq, mul_assoc, mul_assoc ((T⁻¹)^h) P,
      ← mul_assoc P, ← mul_assoc P, Matrix.mul_nonsing_inv P
        ((Matrix.isUnit_iff_isUnit_det P).mp hp), one_mul]
  rw [mul_assoc, push, ← mul_assoc, cancel, one_mul]

#print axioms transportTaylorPower38
end Q484.Crystal
