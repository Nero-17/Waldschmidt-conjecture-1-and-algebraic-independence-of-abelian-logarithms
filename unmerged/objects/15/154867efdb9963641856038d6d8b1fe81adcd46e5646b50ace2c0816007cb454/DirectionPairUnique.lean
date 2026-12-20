import Q484.SignedDirection.Polarization

namespace Q484.Signed
open Module
open scoped Matrix Classical

theorem regulatorPairing.unique {L W E κ : Type*} [Field L] [CharZero L]
    [AddCommGroup W] [Module L W] [AddCommGroup E] [Module ℚ E]
    [Fintype κ] [DecidableEq κ]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L)
    (ω η : W) (pair : W →ₗ[L] W →ₗ[L] L)
    {U : Submodule ℚ E} (c : Basis κ ℚ U) (m : L)
    (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (d : L) (hd : d ≠ 0) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    {x y : W} (hx : regulatorPairing Q T ω η pair c x m)
    (hy : regulatorPairing Q T ω η pair c y m) : x = y := by
  have h₀ := (hx 0 (Or.inl rfl)).trans (hy 0 (Or.inl rfl)).symm
  have h₁ := (hx 1 (Or.inr rfl)).trans (hy 1 (Or.inr rfl)).symm
  simp only [zero_smul,add_zero] at h₀
  simp only [one_smul,map_add,h₀,add_right_inj] at h₁
  have decomp (v : W) : v = e v 0 • ω + e v 1 • η := by
    apply e.injective
    rw [map_add,map_smul,map_smul,heω,heη]
    funext i
    fin_cases i <;> simp
  rw [decomp x,decomp y] at h₀ h₁
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    pω,pη,pωη,pηω,mul_zero,zero_add,add_zero] at h₀ h₁
  rw [decomp x,decomp y,mul_right_cancel₀ hd h₀,mul_right_cancel₀ (neg_ne_zero.mpr hd) h₁]

#print axioms regulatorPairing.unique
end Q484.Signed
