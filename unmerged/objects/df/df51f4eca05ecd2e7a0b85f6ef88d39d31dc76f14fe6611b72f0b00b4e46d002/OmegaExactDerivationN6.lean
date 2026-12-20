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
local notation "C" => (powerBaseObject E).variety
local notation "F" => (powerBaseObject E).variety.left.functionField
variable [IsIntegral C.left] [Algebra Ω F]
    [∀ x : fieldSource Ω ⟶ C, IsScalarTower Ω (stollStalk C x) F]
    (U : C.left.Opens) [Nonempty U] (t : Γ(C.left,U))
    (h : ∀ (u : (powerBaseObject E).points) (hu : pointSupport C u.toMul ∈ U),
      ∃ b, ∃ e : (descentCurve Ω).Nonsingular (sectionValue U t u.toMul.left hu) b,
        c.coordinates.t Ω ((extendedPoints E).symm u) = .some _ b e)
include h in
theorem omegaExactTranscendentalN6 : Transcendental Ω (C.left.germToFunctionField U t) := by
  intro alg
  have surj : Function.Bijective (algebraMap Ω (algebraicClosure Ω F)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨a,ha⟩ := surj.2 ⟨_,mem_algebraicClosure_iff.mpr alg⟩
  have he : algebraMap Ω F a = C.left.germToFunctionField U t :=
    congrArg (fun z : algebraicClosure Ω F => (z : F)) ha
  have constant (x : fieldSource Ω ⟶ C) (hx : pointSupport C x ∈ U) :
      sectionValue U t x.left hx = a := by
    have heq : C.left.presheaf.germ U _ hx t = algebraMap Ω (stollStalk C x) a := by
      apply IsFractionRing.injective (stollStalk C x) F
      rw [C.left.algebraMap_germ_eq_germToFunctionField hx t, ← IsScalarTower.algebraMap_apply, he]
    rw [← stoll_augmentation_section (A := C) (e := x) U hx, heq]
    exact (stollResidue C x).commutes a
  have hi := omegaOpenInfiniteN6 E c U (Set.nonempty_coe_sort.mp inferInstance)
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
theorem omegaExactDerivationN6 [Algebra.EssFiniteType Ω F] :
    ∃ D : Derivation Ω F F, D (C.left.germToFunctionField U t) = 1 :=
  transcendental_field_derivation (omegaExactTranscendentalN6 E c U t h)
#print axioms omegaExactDerivationN6
end Q484.Unnumbered
