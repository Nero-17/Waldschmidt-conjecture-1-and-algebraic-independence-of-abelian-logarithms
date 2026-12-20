import Q484.TenBridge.Geometry
import Q484.TenBridge.Tangent
import Q484.Main.SurfaceWeierstrass

namespace Q484.TenBridge
open Q484.Geometry Q484.Curve Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

/-- The standard projective cubic y²z = x³ - xz² as an elliptic curve.
The scalings refer to this very same choice of homogeneous coordinates
(Milne, Elliptic Curves II.2.1(a,b), II.1.5–1.6). The last field identifies its
tangent vectors by the equation on the affine chart y = 1. -/
structure CubicPresentation where
  E : AbelianVariety ℚ
  c : CubicRepresentatives E
  scalings : cubicScalings E c
  coordinates : lieSpace E.variety E.origin →ₗ[ℚ] ℚ × ℚ
  faithful : Function.Injective coordinates
  chart : ∀ a b : ℚ, (a,b) ∈ LinearMap.range coordinates ↔
    (TrivSqZeroExt.inr b : DualNumber ℚ) = (TrivSqZeroExt.inr a : DualNumber ℚ)^3 -
      (TrivSqZeroExt.inr a : DualNumber ℚ) * (TrivSqZeroExt.inr b : DualNumber ℚ)^2

set_option maxHeartbeats 2000000 in
theorem surface_exists [DecidableEq Ω] (presentation : Nonempty CubicPresentation)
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
  obtain ⟨⟨E,c,scaling,coordinates,faithful,chart⟩⟩ := presentation
  obtain ⟨g,hg,h⟩ := cubicCM_from_scalings E c scaling
  have dim := cubic_tangent_dimension E coordinates faithful chart
  obtain ⟨C₀,h₀⟩ := traceChartOfDim E dim
  obtain ⟨B,q,hq,lim,hd,π,hπ,hm,_,X,hX,hlog⟩ :=
    surface_weierstrass_counterexample E c g h dim (nagellLutz_specialize nl)
  obtain ⟨C,hC,he,hl⟩ := hlog C₀ h₀
  exact ⟨E,B,q,hq,lim,hd,π,hπ,hm,X,hX,C₀,h₀,C,hC,⟨_,he⟩,hl⟩

#print axioms surface_exists
end
end Q484.TenBridge

