import JPackCubicChart
import Q484.TenBridge.D11CubicQuotient
namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry Q484.TenBridge
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 3600000
attribute [local instance] Lie.localAlgebra sectionAlgebra Lie.scalarModule Lie.scalarComm

open WeierstrassCurve.Projective

theorem cubic_quotient_dx_rank [DecidableEq Ω] (E : AbelianVariety ℚ)
    (points : ∀ (K : Type) [Field K] [CharZero K],
      E.pointsOver K ≃ Quotient (tripleScaling (descentProjective K)))
    (add : ∀ (K : Type) [Field K] [CharZero K] (x y : E.pointsOver K),
      (points K (x + y)).out.val ≈ (descentProjective K).add
        (points K x).out.val (points K y).out.val)
    (base : ∀ {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
      (φ : K →+* L) (x : E.pointsOver K),
      (points L (restrictPoints E.variety (ellipticFieldArrow φ) x)).out.val ≈
        φ ∘ (points K x).out.val)
    (scaling : cubicScalings E (d11CubicOfQuotient E points add base))
    (parameter : lieSpace E.variety E.origin ≃ₗ[ℚ] ℚ)
    (nl : ShortNagellLutz)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L] :
    let P := cubicOfTangentParameter E (d11CubicOfQuotient E points add base) scaling parameter
    ∃ C : (powerBaseObject P.E).parameters (Fin 1),
    (powerBaseObject P.E).goodParameters C ∧ ∃ log : (powerBaseObject P.E).points →+ (Fin 1 → L),
      (powerBaseObject P.E).normalizedLog p C log ∧
      ∀ (r : Ω) (hr : r^2 = 5),
        let x := counterTwist r hr counterP
        let e := (P.c.coordinates.t Ω).symm.trans (extendedPoints P.E)
        let u := (2 / algebraMap Ω L r) * log (e x) 0
        let v := (2 / algebraMap Ω L r) * log (e (ellipticCM algebraicI algebraicI_sq x)) 0
        u ≠ 0 ∧ v = algebraMap Ω L algebraicI * u ∧
          LinearIndependent ℚ ![u,v] ∧ (counterMatrix u v).rank = 1 ∧
          structuralRank ℚ (counterMatrix u v) = 2 := by
  intro P
  exact cubic_dx_rankN6 P nl p L

end
end Q484.Unnumbered
