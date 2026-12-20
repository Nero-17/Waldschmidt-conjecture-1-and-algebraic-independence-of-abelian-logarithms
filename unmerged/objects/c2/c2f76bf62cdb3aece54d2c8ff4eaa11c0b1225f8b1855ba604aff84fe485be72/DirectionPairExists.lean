import Q484.SignedDirection.Polarization
namespace Q484.Signed
open Module
open scoped Matrix Classical
variable {L W E κ : Type*} [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    [AddCommGroup E] [Module ℚ E] [Fintype κ] [DecidableEq κ]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L)
    (ω η : W) (pair : W →ₗ[L] W →ₗ[L] L)

theorem regulatorPairing_exists
    (d : L) (hd : d ≠ 0) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    {U : Submodule ℚ E} (c : Basis κ ℚ U) (m : L) :
    ∃ x : W, regulatorPairing Q T ω η pair c x m := by
  let value := fun z : L =>
    let height := fun x : E => -T x x - z * Q x ^ 2
    (Matrix.of fun i j => height (c i + c j) - height (c i) - height (c j)).det / m^2 /
      pair ω (η + z • ω) ^ (Fintype.card κ - 1)
  refine ⟨(value 0 / d) • ω + ((value 0 - value 1) / d) • η, ?_⟩
  intro z hz
  change pair _ _ = value z
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, pω, pη, pωη, pηω]
  rcases hz with rfl | rfl <;> field_simp <;> ring

#print axioms regulatorPairing_exists
end Q484.Signed
