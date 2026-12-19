import Q484.TenBridge.D11SurfaceMap

namespace Q484.TenBridge
open Q484.Geometry Q484.Curve Q484.Rank CategoryTheory AlgebraicGeometry
open WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

theorem d11_chart_ratio23 (Q R : Fin 3 → Ω) (j : Fin 3)
    (hq : Q j ≠ 0) (hr : R j ≠ 0)
    (coord : ∀ k, Q k / Q j = R k / R j) : Q ≈ R := by
  refine ⟨Units.mk0 (Q j / R j) (div_ne_zero hq hr), ?_⟩
  funext k
  change Q j / R j * R k = Q k
  rw [div_mul_eq_mul_div, div_eq_iff hr, mul_comm (Q j)]
  exact ((div_eq_div_iff hq hr).mp (coord k)).symm

/-- Local ratios on any chart of the diagonal change suffice, including
the Y chart at infinity. The same morphism acts at every geometric point. -/
theorem d11_chart_action23 [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E)
    (g : ambientBase E.variety Ω ⟶ ambientBase E.variety Ω)
    (charts : ∀ x : schemePoints (ambientBase E.variety Ω) (fieldSource Ω),
      let P := (c.rep Ω ((extendedPoints E).symm x)).val
      let Q := (c.rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))).val
      let R := ![(-algebraicI)^2 * P 0, (-algebraicI)^3 * P 1, P 2]
      ∃ j : Fin 3, Q j ≠ 0 ∧ R j ≠ 0 ∧ ∀ k, Q k / Q j = R k / R j) :
    ∀ x : schemePoints (ambientBase E.variety Ω) (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm x)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2] := by
  have h₂ : (-algebraicI)^2 = -1 := by rw [neg_sq, algebraicI_sq]
  have h₃ : (-algebraicI)^3 = algebraicI := by rw [pow_succ, h₂, neg_one_mul, neg_neg]
  intro x
  obtain ⟨j,hq,hr,h⟩ := charts x
  simpa only [h₂,h₃,neg_one_mul] using
    d11_chart_ratio23
      (c.rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))).val
      ![(-algebraicI)^2 * (c.rep Ω ((extendedPoints E).symm x)).val 0,
        (-algebraicI)^3 * (c.rep Ω ((extendedPoints E).symm x)).val 1,
        (c.rep Ω ((extendedPoints E).symm x)).val 2] j hq hr h

#print axioms d11_chart_ratio23
#print axioms d11_chart_action23
end
end Q484.TenBridge
