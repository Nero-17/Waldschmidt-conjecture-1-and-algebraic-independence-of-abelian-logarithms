import Q484.Curve.ProjectiveCoordinates
namespace Q484.Curve
open Q484.Geometry WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
noncomputable section
def d11CubicOfQuotient (E : AbelianVariety ℚ)
    (p : ∀ (K : Type) [Field K] [CharZero K],
      E.pointsOver K ≃ Quotient (tripleScaling (descentProjective K)))
    (add : ∀ (K : Type) [Field K] [CharZero K] (x y : E.pointsOver K),
      (p K (x + y)).out.val ≈ (descentProjective K).add
        (p K x).out.val (p K y).out.val)
    (base : ∀ {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
      (φ : K →+* L) (x : E.pointsOver K),
      (p L (restrictPoints E.variety (ellipticFieldArrow φ) x)).out.val ≈
        φ ∘ (p K x).out.val) : CubicRepresentatives E where
  rep K _ _ x := (p K x).out
  separate K _ _ x y h := by
    apply (p K).injective
    exact (Quotient.out_eq (p K x)).symm.trans
      ((show Quotient.mk (tripleScaling (descentProjective K)) (p K x).out = Quotient.mk (tripleScaling (descentProjective K)) (p K y).out from Quotient.sound h).trans (Quotient.out_eq (p K y)))
  exhaust K _ _ P := by
    let q := Quotient.mk (tripleScaling (descentProjective K)) P
    refine ⟨(p K).symm q, ?_⟩
    rw [Equiv.apply_symm_apply]
    have hr := Quotient.exact (Quotient.out_eq q)
    exact hr
  plus := add
  base := base
#print axioms d11CubicOfQuotient
end
end Q484.Curve

