import Q484.Curve.SectionTwelveCubic

namespace Q484.Curve
open Q484.Geometry WeierstrassCurve WeierstrassCurve.Projective CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section

/-- Recover the projective addition clause from the usual affine group law
including the point at infinity, without assuming a projective formula. -/
theorem cubic_add_of_affine {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (P Q R : ellipticTriple (descentProjective K))
    (h : tripleToAffine (descentProjective K) R =
      tripleToAffine (descentProjective K) P + tripleToAffine (descentProjective K) Q) :
    R.val ≈ (descentProjective K).add P.val Q.val := by
  let pt : ellipticTriple (descentProjective K) → (descentProjective K).Point := fun T =>
    Point.mk (point := ⟦T.val⟧)
      ((ellipticTriple_iff (descentProjective K) T.val).mpr T.property)
  have eq : pt R = pt P + pt Q := by
    apply (Point.toAffineAddEquiv (descentProjective K)).injective
    rw [map_add]
    exact h
  have e : (⟦R.val⟧ : PointClass K) = ⟦(descentProjective K).add P.val Q.val⟧ := Point.ext_iff.mp eq
  exact Quotient.exact e

def cubicRepresentativesOfAffine (E : AbelianVariety ℚ)
    (rep : ∀ (K : Type) [Field K] [CharZero K], E.pointsOver K → ellipticTriple (descentProjective K))
    (separate : ∀ (K : Type) [Field K] [CharZero K] (x y : E.pointsOver K),
      (rep K x).val ≈ (rep K y).val → x = y)
    (exhaust : ∀ (K : Type) [Field K] [CharZero K] (P : ellipticTriple (descentProjective K)),
      ∃ x, (rep K x).val ≈ P.val)
    (base : ∀ {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
      (φ : K →+* L) (x : E.pointsOver K),
      (rep L (restrictPoints E.variety (ellipticFieldArrow φ) x)).val ≈ φ ∘ (rep K x).val)
    (chord : ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (x y : E.pointsOver K),
      tripleToAffine (descentProjective K) (rep K (x+y)) =
      tripleToAffine (descentProjective K) (rep K x) + tripleToAffine (descentProjective K) (rep K y)) :
    CubicRepresentatives E where
  rep := rep
  separate := separate
  exhaust := exhaust
  base := base
  plus := by
    intro K _ _ x y
    classical
    exact cubic_add_of_affine _ _ _ (chord K x y)

#print axioms cubicRepresentativesOfAffine
end
end Q484.Curve
