import Q484.Unnumbered.ChordGenericSlopeN6
import Q484.Curve.TranscendentalDerivation
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000

theorem omega_x_transcendental (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    {F : Type} [Field F] [CharZero F] [Algebra Ω F]
    (y : (powerBaseObject E).pointsOver F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) = genericPoint (powerBaseObject E).variety.left) :
    Transcendental Ω ((c.rep F (omegaForget E y)).val 0 / (c.rep F (omegaForget E y)).val 2) := by
  intro h
  have surj : Function.Bijective (algebraMap Ω (algebraicClosure Ω F)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨a,ha⟩ := surj.2 ⟨_,mem_algebraicClosure_iff.mpr h⟩
  let Q := (c.rep F (omegaForget E y)).val
  have he : algebraMap Ω F a = Q 0 / Q 2 :=
    congrArg (fun z : algebraicClosure Ω F => (z : F)) ha
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a^3 - a) (show (2 : ℕ) ≠ 0 by decide)
  let T : ellipticTriple (descentProjective Ω) := ⟨![a,b,1], by
    constructor
    · intro hz
      have : (1 : Ω) = 0 := congrFun hz 2
      exact one_ne_zero this
    · apply (equation_of_Z_ne_zero (show (![a,b,1] : Fin 3 → Ω) 2 ≠ 0 from one_ne_zero)).mpr
      apply (descentCurveEquation _ _).mpr
      simpa using hb⟩
  obtain ⟨p, u, hu⟩ := c.exhaust Ω T
  let x := extendedPoints E p
  have hc : omegaForget E ((powerBaseObject E).extend F x) =
      restrictPoints E.variety (ellipticFieldArrow (algebraMap Ω F)) ((extendedPoints E).symm x) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (fieldSpecMap Ω F ≫ x.toMul.left) ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
      fieldSpecMap Ω F ≫ x.toMul.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω)
    exact (Category.id_comp _).trans (Category.assoc _ _ _)
  obtain ⟨v,hv⟩ := c.base (algebraMap Ω F) ((extendedPoints E).symm x)
  rw [← hc, show (extendedPoints E).symm x = p from (extendedPoints E).symm_apply_apply _, ← hu] at hv
  let P := (c.rep F (omegaForget E ((powerBaseObject E).extend F x))).val
  have hp : P 2 ≠ 0 := by
    unfold P
    rw [← hv]
    exact mul_ne_zero v.ne_zero ((map_ne_zero_iff _ (algebraMap Ω F).injective).mpr
      (mul_ne_zero u.ne_zero one_ne_zero))
  apply (chord_generic_slope E c y hy x hp).2.2.1
  rw [← hv]
  change (v : F) * algebraMap Ω F ((u : Ω) * a) * Q 2 -
    Q 0 * ((v : F) * algebraMap Ω F ((u : Ω) * 1)) = 0
  have hq : Q 2 ≠ 0 := omega_finite E c y (omegaGeneric_nonconstant E c y hy)
  rw [mul_one, map_mul, he]
  field_simp
  <;> ring

theorem omega_x_derivation (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    {F : Type} [Field F] [CharZero F] [Algebra Ω F] [Algebra.EssFiniteType Ω F]
    (y : (powerBaseObject E).pointsOver F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) = genericPoint (powerBaseObject E).variety.left) :
    ∃ D : Derivation Ω F F, D ((c.rep F (omegaForget E y)).val 0 / (c.rep F (omegaForget E y)).val 2) = 1 :=
  transcendental_field_derivation (omega_x_transcendental E c y hy)

#print axioms omega_x_derivation
end Q484.Unnumbered
