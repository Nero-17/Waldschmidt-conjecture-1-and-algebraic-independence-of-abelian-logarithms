import Q484.Unnumbered.ChordPlusN6
import Q484.Unnumbered.OmegaGenericNonconstantN6
import Q484.Unnumbered.OmegaFiniteN6
import Q484.Unnumbered.TranslationGenericPointN6
namespace Q484.Unnumbered
open Q484.Curve Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000

private theorem chord_same_x {L : Type} [Field L] [CharZero L] [DecidableEq L]
    {a b d f : L} (h : (descentCurve L).Nonsingular a b)
    (k : (descentCurve L).Nonsingular d f) (e : a = d) :
    WeierstrassCurve.Affine.Point.some a b h = .some d f k ∨
    WeierstrassCurve.Affine.Point.some a b h = -WeierstrassCurve.Affine.Point.some d f k := by
  subst d
  have he := ((descentCurveEquation a b).mp h.1).trans ((descentCurveEquation a f).mp k.1).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · subst b
    exact Or.inl rfl
  · right
    rw [WeierstrassCurve.Affine.Point.neg_some,WeierstrassCurve.Affine.Point.some.injEq]
    simp [WeierstrassCurve.Affine.negY,descentCurve,he]

theorem chord_generic_slope (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    {L : Type} [Field L] [CharZero L] [Algebra Ω L]
    (y : (powerBaseObject E).pointsOver L)
    (hy : y.toMul.left (⊥ : PrimeSpectrum L) = genericPoint (powerBaseObject E).variety.left)
    (x : (powerBaseObject E).points) :
    let P := (c.rep L (omegaForget E ((powerBaseObject E).extend L x))).val
    let Q := (c.rep L (omegaForget E y)).val
    let R := (c.rep L (omegaForget E (Additive.ofMul (y.toMul ≫ pointTranslation x)))).val
    P 2 ≠ 0 → Q 2 ≠ 0 ∧ R 2 ≠ 0 ∧ P 0 * Q 2 - Q 0 * P 2 ≠ 0 ∧ chordCleared P Q R := by
  intro P Q R hp
  let z : (powerBaseObject E).pointsOver L := Additive.ofMul (y.toMul ≫ pointTranslation x)
  have hq : Q 2 ≠ 0 := omega_finite E c y (omegaGeneric_nonconstant E c y hy)
  have hr : R 2 ≠ 0 := omega_finite E c z
    (omegaGeneric_nonconstant E c z (translation_generic_point E y hy x))
  have hd : P 0 * Q 2 - Q 0 * P 2 ≠ 0 := by
    intro h
    have he := ((div_eq_div_iff hp hq).mpr (sub_eq_zero.mp h)).symm
    have ha : (descentProjective L).Nonsingular Q := (ellipticTriple_iff _ _).mpr
      (c.rep L (omegaForget E y)).property
    have hb : (descentProjective L).Nonsingular P := (ellipticTriple_iff _ _).mpr
      (c.rep L (omegaForget E ((powerBaseObject E).extend L x))).property
    have h' : c.affineEquiv L (omegaForget E y) =
        c.affineEquiv L (omegaForget E ((powerBaseObject E).extend L x)) ∨
        c.affineEquiv L (omegaForget E y) =
        -c.affineEquiv L (omegaForget E ((powerBaseObject E).extend L x)) := by
      change WeierstrassCurve.Projective.Point.toAffine (descentProjective L) Q =
        WeierstrassCurve.Projective.Point.toAffine (descentProjective L) P ∨
        WeierstrassCurve.Projective.Point.toAffine (descentProjective L) Q =
        -WeierstrassCurve.Projective.Point.toAffine (descentProjective L) P
      rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero ha hq,
        WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hb hp]
      exact chord_same_x _ _ he
    rcases h' with h'|h'
    · apply omegaGeneric_nonconstant E c y hy x
      exact (tripleToAffine_eq_iff _ _ _).mp h'
    · apply omegaGeneric_nonconstant E c y hy (-x)
      rw [map_neg,map_neg]
      apply (tripleToAffine_eq_iff _ _ _).mp
      exact h'.trans (map_neg (c.affineEquiv L) _).symm
  refine ⟨hq,hr,hd,?_⟩
  let s : (powerBaseObject E).variety ⟶ fieldSource Ω :=
    Over.homMk (powerBaseObject E).variety.hom (Category.comp_id _)
  have hs : y.toMul ≫ s = fieldPointArrow Ω L := Over.OverMorphism.ext (Over.w y.toMul)
  have hz : z = (powerBaseObject E).extend L x + y := by
    apply Additive.toMul.injective
    change y.toMul ≫ ((s ≫ x.toMul) * 𝟙 _) = (fieldPointArrow Ω L ≫ x.toMul) * y.toMul
    rw [MonObj.comp_mul, ← Category.assoc, hs, Category.comp_id]
  have eq : R = (c.rep L (omegaForget E ((powerBaseObject E).extend L x) + omegaForget E y)).val := by
    change (c.rep L (omegaForget E z)).val = _
    rw [hz,map_add]
  rw [eq] at hr ⊢
  exact chord_plusN6 E c _ _ hp hq hr hd

#print axioms chord_generic_slope
end Q484.Unnumbered
