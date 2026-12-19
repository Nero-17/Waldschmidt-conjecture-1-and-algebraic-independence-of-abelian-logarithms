import Mathlib

namespace Q484.CrystalFull
open WeierstrassCurve

private theorem deuring72_quadratic_mem {K : Type*} [Field K]
    (B : ValuationSubring K) (a b : B) (x : K)
    (e : x ^ 2 + B.toSubring.subtype a * x + B.toSubring.subtype b = 0) :
    x ∈ B := by
  rcases B.mem_or_inv_mem x with h | h
  · exact h
  by_cases hz : x = 0
  · rw [hz]; exact B.zero_mem
  have he : x = -(B.toSubring.subtype a + B.toSubring.subtype b * x⁻¹) := by
    apply mul_right_cancel₀ hz
    rw [neg_mul, add_mul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
    linear_combination e
  rw [he]
  exact (-(a + b * (⟨x⁻¹,h⟩ : B))).property

/- The second and sixth Weierstrass coefficients give monic equations
for the shear and ordinate translation, even in residue characteristic two. -/
set_option maxHeartbeats 800000 in
theorem deuring72_neron_integral {K : Type*} [Field K]
    (B : ValuationSubring K) (V W : WeierstrassCurve B) (v : VariableChange K)
    (eq : v • V.map B.toSubring.subtype = W.map B.toSubring.subtype)
    (hu : ∃ u : Bˣ, B.toSubring.subtype (u : B) = (v.u : K))
    (hr : v.r ∈ B) :
    ∃ w : VariableChange B, w.map B.toSubring.subtype = v := by
  obtain ⟨u,hu⟩ := hu
  let r : B := ⟨v.r,hr⟩
  have h₂ := congrArg (fun C : WeierstrassCurve K => C.a₂) eq
  have h₆ := congrArg (fun C : WeierstrassCurve K => C.a₆) eq
  rw [variableChange_a₂] at h₂
  rw [variableChange_a₆] at h₆
  have h₂' := congrArg (fun x : K => (v.u : K)^2 * x) h₂
  have h₆' := congrArg (fun x : K => (v.u : K)^6 * x) h₆
  rw [← mul_assoc, ← mul_pow, v.u.mul_inv, one_pow, one_mul] at h₂' h₆'
  have hs : v.s ∈ B := by
    apply deuring72_quadratic_mem B V.a₁ ((u : B)^2 * W.a₂ - V.a₂ - 3 * r)
    simp only [map_sub, map_mul, map_pow, map_ofNat, hu,
      show B.toSubring.subtype r = v.r from rfl]
    dsimp only [WeierstrassCurve.map] at h₂'
    linear_combination -h₂'
  have ht : v.t ∈ B := by
    apply deuring72_quadratic_mem B (V.a₃ + r * V.a₁)
      ((u : B)^6 * W.a₆ - V.a₆ - r * V.a₄ - r^2 * V.a₂ - r^3)
    simp only [map_add, map_sub, map_mul, map_pow, hu,
      show B.toSubring.subtype r = v.r from rfl]
    dsimp only [WeierstrassCurve.map] at h₆'
    linear_combination -h₆'
  refine ⟨⟨u,r,⟨v.s,hs⟩,⟨v.t,ht⟩⟩,?_⟩
  ext <;> first | exact hu | rfl

#print axioms deuring72_neron_integral

end Q484.CrystalFull
