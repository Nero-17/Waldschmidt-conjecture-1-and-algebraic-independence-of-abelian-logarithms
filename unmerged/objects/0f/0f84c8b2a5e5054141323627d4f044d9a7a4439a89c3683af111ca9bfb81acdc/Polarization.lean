import Q484.SignedDirection.Regulator
namespace Q484.Signed
open Module
open scoped Matrix Classical
variable {L W E κ : Type*} [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    [AddCommGroup E] [Module ℚ E] [Fintype κ] [DecidableEq κ]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L)
    (ω η : W) (pair : W →ₗ[L] W →ₗ[L] L)

/-- The two BPR quadratic heights and the AC II pairing on a rational basis. -/
def regulatorPairing {U : Submodule ℚ E} (c : Basis κ ℚ U) (reg : W) (m : L) : Prop :=
  ∀ z : L, z = 0 ∨ z = 1 →
    let height := fun x : E => -T x x - z * Q x ^ 2
    pair reg (η + z • ω) =
      (Matrix.of fun i j => height (c i + c j) - height (c i) - height (c j)).det / m^2 /
        pair ω (η + z • ω) ^ (Fintype.card κ - 1)

theorem regulatorPairing.raw (hs : ∀ x y, T x y = T y x)
    {U : Submodule ℚ E} (c : Basis κ ℚ U) (reg : W) (m : L)
    (hr : regulatorPairing Q T ω η pair c reg m) : rawPR Q T ω η pair c reg m := by
  intro z hz
  let height := fun x : E => -T x x - z * Q x ^ 2
  have h : (Matrix.of fun i j => height (c i + c j) - height (c i) - height (c j)) =
      (-2 : L) • ((Matrix.of fun i j => T (c i) (c j)) +
        z • Matrix.vecMulVec (fun i => Q (c i)) (fun i => Q (c i))) := by
    ext i j
    simp only [height,Matrix.of_apply,Matrix.smul_apply,Matrix.add_apply,
      Matrix.vecMulVec_apply,smul_eq_mul,map_add,LinearMap.add_apply]
    rw [hs (c j) (c i)]
    ring
  rw [← h]
  exact hr z hz

#print axioms regulatorPairing.raw
end Q484.Signed
