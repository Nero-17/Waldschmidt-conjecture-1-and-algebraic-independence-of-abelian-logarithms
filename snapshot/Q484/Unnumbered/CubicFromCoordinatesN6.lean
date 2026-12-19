import Q484.Curve.ProjectiveCoordinates

namespace Q484.Curve
open Q484.Geometry WeierstrassCurve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj Classical
noncomputable section

private def mapTripleN6 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (φ : K →+* L) (P : ellipticTriple (descentProjective K)) :
    ellipticTriple (descentProjective L) := by
  refine ⟨φ ∘ P.val, ?_, (Projective.equation_iff _).mpr ?_⟩
  · intro h
    apply P.property.1
    funext i
    apply φ.injective
    simpa using congrFun h i
  · have he := (Projective.equation_iff _).mp P.property.2
    simp [descentProjective, descentCurve, WeierstrassCurve.toProjective] at he
    simpa [descentProjective, descentCurve, WeierstrassCurve.toProjective] using congrArg φ he

variable {E : AbelianVariety ℚ}

theorem EllipticCoordinates.representativesN6 (c : EllipticCoordinates E) :
    ∃ d : CubicRepresentatives E, ∀ (K : Type) [Field K] [CharZero K] (x : E.pointsOver K),
      tripleToAffine (descentProjective K) (d.rep K x) = c.t K x := by
  let rep := fun (K : Type) [Field K] [CharZero K] (x : E.pointsOver K) =>
    (tripleToAffine_surjective (descentProjective K) (c.t K x)).choose
  have hr (K : Type) [Field K] [CharZero K] (x : E.pointsOver K) :
      tripleToAffine (descentProjective K) (rep K x) = c.t K x :=
    (tripleToAffine_surjective (descentProjective K) (c.t K x)).choose_spec
  refine ⟨{ rep := rep, separate := ?_, exhaust := ?_, plus := ?_, base := ?_ }, hr⟩
  · intro K _ _ x y h
    apply (c.t K).injective
    exact (hr K x).symm.trans (((tripleToAffine_eq_iff _ _ _).mpr h).trans (hr K y))
  · intro K _ _ P
    obtain ⟨x,hx⟩ := (c.t K).surjective (tripleToAffine (descentProjective K) P)
    exact ⟨x, (tripleToAffine_eq_iff _ _ _).mp ((hr K x).trans hx)⟩
  · intro K _ _ x y
    let Q (z : E.pointsOver K) : (descentProjective K).Point :=
      Point.mk (point := ⟦(rep K z).val⟧)
        ((ellipticTriple_iff _ _).mpr (rep K z).property)
    have h : Q (x+y) = Q x + Q y := by
      apply (Point.toAffineAddEquiv (descentProjective K)).injective
      rw [map_add]
      exact (hr K (x+y)).trans ((map_add (c.t K) x y).trans
        (congrArg₂ (· + ·) (hr K x).symm (hr K y).symm))
    exact Quotient.exact (Point.ext_iff.mp h)
  · intro K L _ _ _ _ φ x
    have h := descentProjective_natural φ (rep K x) (mapTripleN6 φ (rep K x))
      (show (φ ∘ (rep K x).val) ≈ (φ ∘ (rep K x).val) from Setoid.refl _)
    rw [hr, c.natural] at h
    exact (tripleToAffine_eq_iff _ _ _).mp
      ((hr L (restrictPoints E.variety (ellipticFieldArrow φ) x)).trans h)

#print axioms EllipticCoordinates.representativesN6
end
end Q484.Curve
