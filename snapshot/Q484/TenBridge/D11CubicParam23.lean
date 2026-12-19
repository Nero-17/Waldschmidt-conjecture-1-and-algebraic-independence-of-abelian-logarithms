import Q484.TenBridge.D11CubicQuotient

namespace Q484.Curve
open Q484.Geometry WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
noncomputable section

theorem d11CubicParam23 (E : AbelianVariety ℚ)
    (p : ∀ (K : Type) [Field K] [CharZero K],
      E.pointsOver K ≃ Quotient (tripleScaling (descentProjective K)))
    (add : ∀ (K : Type) [Field K] [CharZero K] (x y : E.pointsOver K),
      (p K (x + y)).out.val ≈ (descentProjective K).add
        (p K x).out.val (p K y).out.val)
    (base : ∀ {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
      (φ : K →+* L) (x : E.pointsOver K),
      (p L (restrictPoints E.variety (ellipticFieldArrow φ) x)).out.val ≈
        φ ∘ (p K x).out.val)
    {K : Type} [Field K] [CharZero K] [DecidableEq K] (x : E.pointsOver K)
    (P : ellipticTriple (descentProjective K))
    (h : p K x = Quotient.mk (tripleScaling (descentProjective K)) P) :
    ellipticParameter ((d11CubicOfQuotient E p add base).coordinates.t K x) =
      -P.val 0 / P.val 1 := by
  have he := Quotient.exact ((Quotient.out_eq (p K x)).trans h)
  change ellipticParameter (tripleToAffine (descentProjective K) (p K x).out) = _
  rw [(tripleToAffine_eq_iff _ _ _).mpr he]
  have hp := (ellipticTriple_iff (descentProjective K) P.val).mpr P.property
  change ellipticParameter (Point.toAffine (descentProjective K) P.val) = _
  by_cases hz : P.val 2 = 0
  · rw [Point.toAffine_of_Z_eq_zero hz, X_eq_zero_of_Z_eq_zero hp.left hz, neg_zero, zero_div]
    rfl
  · rw [Point.toAffine_of_Z_ne_zero hp hz]
    change -(P.val 0 / P.val 2) / (P.val 1 / P.val 2) = _
    rw [← neg_div, div_div_div_cancel_right₀ hz]
#print axioms d11CubicParam23
end
end Q484.Curve
