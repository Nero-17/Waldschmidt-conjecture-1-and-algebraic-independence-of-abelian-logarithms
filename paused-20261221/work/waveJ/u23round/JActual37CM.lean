import Q484.Main.SurfaceWeierstrass
namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
variable [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
local notation "E₀" => ambientBase E.variety Ω

def actual37_cm : E.pointsOver Ω ≃+ E.pointsOver Ω :=
  let f := c.coordinates.t Ω
  let j := ellipticCM algebraicI algebraicI_sq
  { toFun := fun x => f.symm (j (f x))
    invFun := fun x => f.symm (-(j (f x)))
    left_inv := by
      intro x
      simp only [j, AddEquiv.apply_symm_apply, ellipticCM_square, neg_neg,
        AddEquiv.symm_apply_apply]
    right_inv := by
      intro x
      simp only [j, AddEquiv.apply_symm_apply, map_neg, ellipticCM_square, neg_neg,
        AddEquiv.symm_apply_apply]
    map_add' := by
      intro x y
      simp only [map_add] }

theorem actual37_cm_square (x : E.pointsOver Ω) :
    actual37_cm E c (actual37_cm E c x) = -x := by
  change (c.coordinates.t Ω).symm (ellipticCM algebraicI algebraicI_sq
    (c.coordinates.t Ω ((c.coordinates.t Ω).symm
      (ellipticCM algebraicI algebraicI_sq (c.coordinates.t Ω x))))) = -x
  rw [AddEquiv.apply_symm_apply, ellipticCM_square, map_neg, AddEquiv.symm_apply_apply]

theorem actual37_cm_of_rep (x y : E.pointsOver Ω)
    (h : (c.rep Ω y).val ≈ ![-(c.rep Ω x).val 0,
      algebraicI * (c.rep Ω x).val 1, (c.rep Ω x).val 2]) :
    actual37_cm E c x = y := by
  apply (c.coordinates.t Ω).injective
  change c.coordinates.t Ω ((c.coordinates.t Ω).symm
    (ellipticCM algebraicI algebraicI_sq (c.coordinates.t Ω x))) = c.coordinates.t Ω y
  rw [AddEquiv.apply_symm_apply]
  exact cubicCM_triple (c.rep Ω x) (c.rep Ω y) h

theorem actual37_geometric_square
    (g : E₀ ⟶ E₀) [IsMonHom g]
    (changeCoords : ∀ x : schemePoints E₀ (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm x)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    (x : schemePoints E₀ (fieldSource Ω)) :
    (Additive.ofMul ((x.toMul ≫ g) ≫ g) : schemePoints E₀ (fieldSource Ω)) = -x := by
  have h (y : schemePoints E₀ (fieldSource Ω)) :=
    actual37_cm_of_rep E c ((extendedPoints E).symm y)
      ((extendedPoints E).symm (Additive.ofMul (y.toMul ≫ g))) (changeCoords y)
  apply (extendedPoints E).symm.injective
  rw [map_neg]
  exact (h (Additive.ofMul (x.toMul ≫ g))).symm.trans
    ((congrArg (actual37_cm E c) (h x).symm).trans
      (actual37_cm_square E c ((extendedPoints E).symm x)))
end
end Q484.Curve
