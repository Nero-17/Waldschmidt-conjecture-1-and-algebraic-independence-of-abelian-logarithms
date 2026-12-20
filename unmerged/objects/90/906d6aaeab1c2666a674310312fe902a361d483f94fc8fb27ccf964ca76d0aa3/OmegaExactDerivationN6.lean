import Q484.Unnumbered.OmegaOpenInfiniteN6
import Q484.Curve.StollChart
import Q484.Curve.TranscendentalDerivation
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] Lie.localAlgebra
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true

private theorem same_exact_x [DecidableEq Ω]
    {a b d f : Ω} (h : (descentCurve Ω).Nonsingular a b)
    (k : (descentCurve Ω).Nonsingular d f) (e : a = d) :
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

variable [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
variable [IsIntegral (powerBaseObject E).variety.left] [Algebra Ω (powerBaseObject E).variety.left.functionField]
    [∀ x : fieldSource Ω ⟶ (powerBaseObject E).variety, IsScalarTower Ω (stollStalk (powerBaseObject E).variety x) (powerBaseObject E).variety.left.functionField]
    (U : (powerBaseObject E).variety.left.Opens) [Nonempty U] (t : Γ((powerBaseObject E).variety.left,U))
    (h : ∀ (u : (powerBaseObject E).points) (hu : pointSupport (powerBaseObject E).variety u.toMul ∈ U),
      ∃ b, ∃ e : (descentCurve Ω).Nonsingular (sectionValue U t u.toMul.left hu) b,
        c.coordinates.t Ω ((extendedPoints E).symm u) = .some _ b e)
include h in
theorem omegaExactTranscendentalN6 : Transcendental Ω ((powerBaseObject E).variety.left.germToFunctionField U t) := by
  intro alg
  have surj : Function.Bijective (algebraMap Ω (algebraicClosure Ω (powerBaseObject E).variety.left.functionField)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨a,ha⟩ := surj.2 ⟨_,mem_algebraicClosure_iff.mpr alg⟩
  have he : algebraMap Ω (powerBaseObject E).variety.left.functionField a = (powerBaseObject E).variety.left.germToFunctionField U t :=
    congrArg (fun z : algebraicClosure Ω (powerBaseObject E).variety.left.functionField => (z : (powerBaseObject E).variety.left.functionField)) ha
  have constant (x : fieldSource Ω ⟶ (powerBaseObject E).variety) (hx : pointSupport (powerBaseObject E).variety x ∈ U) :
      sectionValue U t x.left hx = a := by
    have heq : (powerBaseObject E).variety.left.presheaf.germ U _ hx t = algebraMap Ω (stollStalk (powerBaseObject E).variety x) a := by
      apply IsFractionRing.injective (stollStalk (powerBaseObject E).variety x) (powerBaseObject E).variety.left.functionField
      rw [(powerBaseObject E).variety.left.algebraMap_germ_eq_germToFunctionField hx t, ← IsScalarTower.algebraMap_apply, he]
    rw [← stoll_augmentation_section (A := (powerBaseObject E).variety) (e := x) U hx, heq]
    exact (stollResidue (powerBaseObject E).variety x).commutes a
  have hi := omegaOpenInfiniteN6 E c U (by obtain ⟨p⟩ := (inferInstance : Nonempty U); exact ⟨p.val,p.property⟩)
  obtain ⟨u,hu⟩ := hi.nonempty
  obtain ⟨b,hb,eb⟩ := h u hu
  apply hi
  apply ((Set.finite_singleton (-u)).insert u).subset
  intro v hv
  obtain ⟨d,hd,ed⟩ := h v hv
  let r := (extendedPoints E).symm.trans (c.coordinates.t Ω)
  have he' : r v = r u ∨ r v = - r u := by
    change c.coordinates.t Ω ((extendedPoints E).symm v) = c.coordinates.t Ω ((extendedPoints E).symm u) ∨
      c.coordinates.t Ω ((extendedPoints E).symm v) = -c.coordinates.t Ω ((extendedPoints E).symm u)
    rw [ed,eb]
    exact same_exact_x hd hb ((constant v.toMul hv).trans (constant u.toMul hu).symm)
  rcases he' with eq|eq
  · exact Or.inl (r.injective eq)
  · exact Or.inr (r.injective (eq.trans (map_neg r u).symm))

include h in
theorem omegaExactDerivationN6 [Algebra.EssFiniteType Ω (powerBaseObject E).variety.left.functionField] :
    ∃ D : Derivation Ω (powerBaseObject E).variety.left.functionField (powerBaseObject E).variety.left.functionField, D ((powerBaseObject E).variety.left.germToFunctionField U t) = 1 :=
  transcendental_field_derivation (omegaExactTranscendentalN6 E c U t h)
#print axioms omegaExactDerivationN6
end Q484.Unnumbered
