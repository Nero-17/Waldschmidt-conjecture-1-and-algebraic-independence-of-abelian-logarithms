import Q484.HeightFull.ActionCartierLine
namespace Q484.HeightFull

variable {I J : Type*} [AddCommGroup I] [Module ℂ I] [AddCommGroup J] [Module ℂ J]

/-- The generators of the ideal of the origin change by p. The dual
coordinate of the old chart is p times that of the new chart. -/
theorem actionCartierDual (old new : I ≃ₗ[ℂ] ℂ) (p : ℂ)
    (change : new.symm 1 = p • old.symm 1) :
    old.toLinearMap = p • new.toLinearMap := by
  apply LinearMap.ext
  intro x
  change old x = p * new x
  have h : new (p • old.symm 1) = 1 := by rw [← change, new.apply_symm_apply]
  rw [map_smul, smul_eq_mul] at h
  have hx : old x • old.symm 1 = x := by
    apply old.injective
    rw [map_smul, old.apply_symm_apply, smul_eq_mul, mul_one]
  calc
    old x = p * (old x * new (old.symm 1)) := by
      rw [mul_left_comm, h, mul_one]
    _ = p * new x := by
      have hn := congrArg new hx
      rw [map_smul, smul_eq_mul] at hn
      rw [hn]

/-- Evaluate the tensor in a fixed linear coordinate of the line fiber. -/
theorem actionCartierPos (pair : (I →ₗ[ℂ] ℂ) →ₗ[ℂ] J →ₗ[ℂ] ℂ)
    (old new : I ≃ₗ[ℂ] ℂ) (j : J) (p : ℂ)
    (change : new.symm 1 = p • old.symm 1)
    {u v : ℂ} (evalU : u = pair old.toLinearMap j) (evalV : v = pair new.toLinearMap j) :
    u = v * p := by
  rw [evalU, evalV, actionCartierDual old new p change, map_smul,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

theorem actionCartierNeg (pair : (I →ₗ[ℂ] ℂ) →ₗ[ℂ] J →ₗ[ℂ] ℂ)
    (dual : I →ₗ[ℂ] ℂ) (old new : J) (r : ℂ) (change : new = r • old)
    {u w : ℂ} (evalU : u = pair dual old) (evalW : w = pair dual new) :
    u * r = w := by
  rw [evalU, evalW, change, map_smul, smul_eq_mul, mul_comm]

#print axioms actionCartierDual
#print axioms actionCartierPos
#print axioms actionCartierNeg
end Q484.HeightFull

