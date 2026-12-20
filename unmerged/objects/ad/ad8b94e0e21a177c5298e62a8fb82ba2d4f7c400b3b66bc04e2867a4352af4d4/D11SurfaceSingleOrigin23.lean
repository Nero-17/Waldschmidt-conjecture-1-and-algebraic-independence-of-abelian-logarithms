import Q484.TenBridge.D11SurfaceMap
import Q484.TenBridge.D11CartierOrigin23
import Q484.TenBridge.D11MonHom
import Q484.TenBridge.D11Surface
import Q484.TenBridge.D11Chart
import Q484.TenBridge.Surface
namespace Q484.TenBridge
open Q484.Geometry Q484.Local Q484.Curve Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
attribute [local instance] chartAlgebra
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000 in
theorem d11_surface_single_origin23 [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E)
    (C : RegularChart E.variety E.origin (Fin 1)) (hU : IsAffineOpen C.U)
    (e : D11Ring ≃ₐ[ℚ] Γ(E.variety.left, C.U))
    (ht : chartEvaluation C E.origin C.he (e (d11Var 0)) = 0)
    (g : ambientBase E.variety Ω ⟶ ambientBase E.variety Ω)
    (h : ∀ x : schemePoints (ambientBase E.variety Ω) (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm x)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    (nl : ShortNagellLutz) :
    ∃ E : AbelianVariety ℚ,
    let A := powerBaseObject E
    ∃ (B : AbelianVariety ℚ) (q : Fin 2 → (B.variety ⟶ E.variety)),
      (∀ i, IsMonHom (q i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => E.variety) B.variety q)) ∧
      Module.finrank ℚ (lieSpace B.variety B.origin) = 2 ∧
      ∃ π : Fin 2 → ((powerBaseObject B).variety ⟶ A.variety),
      (∀ i, π i = (Over.pullback (fieldSpecMap ℚ Ω)).map (q i)) ∧
      (∀ i, IsMonHom (π i)) ∧
      ∃ X : Fin 2 → (powerBaseObject B).points,
      (∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0) ∧
      ∃ C₀ : E.parameters (Fin 1), E.goodParameters C₀ ∧
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      (∃ h, C = Q484.Spread.pullChart C₀ (Q484.TangentBase.baseProj E.variety Ω) h) ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L],
      ∃ log : A.points →+ (Fin 1 → L), A.normalizedLog p C log ∧
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ π i)) 0
        Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  exact d11_surface_map E c C hU e (d11SingleOrigin23 E C e hU ht).1 g h nl
#print axioms d11_surface_single_origin23
end
end Q484.TenBridge

