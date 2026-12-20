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
theorem d11_surface_map [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E)
    (C : RegularChart E.variety E.origin (Fin 1)) (hU : IsAffineOpen C.U)
    (e : D11Ring ≃ₐ[ℚ] Γ(E.variety.left, C.U))
    (hz : ∀ i, chartEvaluation C E.origin C.he (e (d11Var i)) = 0)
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
  letI : IsMonHom g := by
    apply d11_isMonHom (powerBaseObject E) g
    let t := (extendedPoints E).symm.trans (c.affineEquiv Ω)
    have hc (x : (powerBaseObject E).points) :
        ellipticCM algebraicI algebraicI_sq (t x) =
          t (Additive.ofMul (x.toMul ≫ g)) :=
      cubicCM_triple _ _ (h x)
    intro x y
    have ha : Additive.ofMul ((x + y).toMul ≫ g) =
        Additive.ofMul (x.toMul ≫ g) + Additive.ofMul (y.toMul ≫ g) := by
      apply t.injective
      exact (hc (x+y)).symm.trans ((congrArg (ellipticCM algebraicI algebraicI_sq)
        (map_add t x y)).trans ((map_add (ellipticCM algebraicI algebraicI_sq) (t x) (t y)).trans
          ((congrArg₂ (· + ·) (hc x) (hc y)).trans (map_add t _ _).symm)))
    exact congrArg Additive.toMul ha
  exact d11_surface E c C hU e hz g h nl

#print axioms d11_surface_map
end
end Q484.TenBridge


