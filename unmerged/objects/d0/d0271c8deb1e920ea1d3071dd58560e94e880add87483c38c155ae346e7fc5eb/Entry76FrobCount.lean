import Q484.Katz.CountEleven

/-!
Q484 §7.6. Planning started 2026-12-17 01:32:12 UTC.
Reuse CountEleven for the finite enumeration. A second kernel enumeration
of 121 coordinate pairs would repeat its work. Instead use the discriminant
criterion once and the map (x,y) ↦ (x,2y) on the two affine models, with
inverse (x,Y) ↦ (x,Y/2). Restrict this bijection to the filtered pairs.
The extra option represents infinity, including when the fibre has y=0.
Only fixed scalar facts require reduction. No sharding is needed.
Verify the type equivalence and the cardinality statement in one VPS
module and inspect the axiom report before integration.
-/

namespace Q484.Katz
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem entry76_points :
    Nat.card (show WeierstrassCurve (ZMod 11) from
      ⟨0,0,0,-(9:ZMod 11)/4,-(3:ZMod 11)/4⟩).toAffine.Point = pointCount11 9 3 := by
  let W : WeierstrassCurve.Affine (ZMod 11) := ⟨0,0,0,-9/4,-3/4⟩
  let pairs := (Finset.univ : Finset (ZMod 11 × ZMod 11)).filter
    (fun P => P.2 ^ 2 = 4 * P.1 ^ 3 - 9 * P.1 - 3)
  have hΔ : W.Δ ≠ 0 := by decide +kernel
  have h₂ : (2 : ZMod 11) ≠ 0 := by decide
  have h₄ : (4 : ZMod 11) ≠ 0 := by decide
  let scale : ZMod 11 × ZMod 11 ≃ ZMod 11 × ZMod 11 := {
    toFun := fun P => (P.1,2*P.2)
    invFun := fun P => (P.1,P.2/2)
    left_inv := fun P => Prod.ext rfl ((div_eq_iff h₂).mpr (mul_comm 2 P.2))
    right_inv := fun P => Prod.ext rfl (mul_div_cancel₀ P.2 h₂) }
  have scale_eq (P : ZMod 11 × ZMod 11) : W.Nonsingular P.1 P.2 ↔ scale P ∈ pairs := by
    rcases P with ⟨x,y⟩
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
      WeierstrassCurve.Affine.equation_iff]
    simp only [pairs,Finset.mem_filter,Finset.mem_univ,true_and,W,scale,Equiv.coe_fn_mk,zero_mul,add_zero]
    have e : 4*(x^3 + (-9/4)*x + -3/4) = 4*x^3 - 9*x - 3 := by
      rw [mul_add,mul_add,← mul_assoc 4 (-9/4),mul_div_cancel₀ _ h₄,mul_div_cancel₀ _ h₄]
      ring
    rw [show (2*y)^2 = 4*y^2 by ring,← e]
    exact ⟨congrArg (4 * ·),fun h => mul_left_cancel₀ h₄ h⟩
  let affine : {P : ZMod 11 × ZMod 11 // W.Nonsingular P.1 P.2} ≃ ↥pairs :=
    Equiv.subtypeEquiv scale scale_eq
  let points : W.Point ≃ Option ↥pairs := W.nonsingularPointEquiv.trans affine.optionCongr
  change Nat.card W.Point = 1 + pairs.card
  rw [Nat.card_congr points,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe,add_comm]

#print axioms entry76_points
end Q484.Katz

