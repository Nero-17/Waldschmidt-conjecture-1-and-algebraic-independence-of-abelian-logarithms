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
theorem d11_surface [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E)
    (C : RegularChart E.variety E.origin (Fin 1)) (hU : IsAffineOpen C.U)
    (e : D11Ring ≃ₐ[ℚ] Γ(E.variety.left, C.U))
    (hz : ∀ i, chartEvaluation C E.origin C.he (e (d11Var i)) = 0)
    (g : ambientBase E.variety Ω ⟶ ambientBase E.variety Ω) [IsMonHom g]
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
  have dim := d11ChartDimension E C e hU hz
  obtain ⟨C₀,h₀⟩ := traceChartOfDim E dim
  obtain ⟨B,q,hq,lim,hd,π,hπ,hm,_,X,hX,hlog⟩ :=
    surface_weierstrass_counterexample E c g h dim (nagellLutz_specialize nl)
  obtain ⟨C,hC,he,hl⟩ := hlog C₀ h₀
  exact ⟨E,B,q,hq,lim,hd,π,hπ,hm,X,hX,C₀,h₀,C,hC,⟨_,he⟩,hl⟩

#print axioms d11_surface
end
end Q484.TenBridge


