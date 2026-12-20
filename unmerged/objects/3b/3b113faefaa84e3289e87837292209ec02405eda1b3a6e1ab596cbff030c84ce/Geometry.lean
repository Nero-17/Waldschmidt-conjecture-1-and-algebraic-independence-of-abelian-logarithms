import Q484.Curve.SectionTwelveCubic

namespace Q484.Curve
open Q484.Geometry Q484.Rank WeierstrassCurve.Projective CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
variable [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
local notation "E₀" => ambientBase E.variety Ω

/-- Milne EC II.2.1 for diagonal changes preserving the coefficient of XZ². -/
def cubicScalings : Prop :=
  ∀ u : Ω, u ^ 4 = 1 → ∃ g : E₀ ⟶ E₀, IsMonHom g ∧
    ∀ x : schemePoints E₀ (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm x)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![u ^ 2 * P.val 0, u ^ 3 * P.val 1, P.val 2]

theorem cubicCM_from_scalings (scaling : cubicScalings E c) :
    ∃ g : E₀ ⟶ E₀, IsMonHom g ∧
    ∀ x : schemePoints E₀ (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm x)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2] := by
  have h₂ : (-algebraicI) ^ 2 = -1 := by rw [neg_sq, algebraicI_sq]
  have h₃ : (-algebraicI) ^ 3 = algebraicI := by rw [pow_succ, h₂, neg_one_mul, neg_neg]
  have h₄ : (-algebraicI) ^ 4 = 1 := by
    rw [show 4 = 2 + 2 from rfl, pow_add, h₂, neg_mul_neg, one_mul]
  obtain ⟨g, hg, h⟩ := scaling (-algebraicI) h₄
  refine ⟨g, hg, fun x => ?_⟩
  simpa only [h₂, h₃, neg_one_mul] using h x

#print axioms cubicCM_from_scalings
end
end Q484.Curve
