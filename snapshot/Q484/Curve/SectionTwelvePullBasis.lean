import Q484.Curve.SectionTwelvePullDegree

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
local notation "divC" => stollPrincipal C hxC π irr

/-- For any basis section nonzero on the image, pull the regular ratios
s_a / s_i back by the scheme morphism g. Their DVR orders form an
effective divisor with precisely the degree used in §12.2. -/
theorem sectionTwelvePullBasis
    (Y : AbelianVariety k) (g : C ⟶ Y.variety)
    (emptySection : ∃ D, stollSections C π irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C π irr D ≠ ⊥)
    {J : Type} (V : Y.points → J → k) (w : J → F)
    (chart : ∀ x i, V (stollCurvePoints C Y g x) i ≠ 0 → w i ≠ 0 ∧ ∀ j, ∃ u : stollStalk C x,
      algebraMap (stollStalk C x) F u = w j / w i ∧ stollResidue C x u = V (stollCurvePoints C Y g x) j / V (stollCurvePoints C Y g x) i)
    (R : Pts →₀ ℤ)
    (frame : ∀ x, ∃ i, V (stollCurvePoints C Y g x) i ≠ 0 ∧ ∃ h : w i ≠ 0,
      R x = divC (Units.mk0 (w i) h)⁻¹ x)
    (a : J) (ha : ∃ x, V (stollCurvePoints C Y g x) a ≠ 0)
    (U : J → Y.variety.left.Opens) (s : ∀ i, Γ(Y.variety.left,U i))
    (mem : ∀ (y : Y.points) i, pointSupport Y.variety y.toMul ∈ U i ↔ V y i ≠ 0)
    (value : ∀ (y : Y.points) i (h : pointSupport Y.variety y.toMul ∈ U i),
      sectionValue (U i) (s i) y.toMul.left h = V y a / V y i) :
    ∃ E : Pts →₀ ℤ, stollDegree E = stollDegree R ∧
      ∀ (x : Pts) (i : J) (h : pointSupport C x ∈ g.left ⁻¹ᵁ U i),
        ∃ (n : ℕ) (u : (stollStalk C x)ˣ), E x = n ∧
          C.left.presheaf.germ (g.left ⁻¹ᵁ U i) _ h
            (g.left.appLE (U i) _ le_rfl (s i)) = u.val * π x ^ n := by
  refine sectionTwelvePullDegree C hxC π irr emptySection existsSection
    (fun x => V (stollCurvePoints C Y g x)) w chart R frame a ha
    (fun i => g.left ⁻¹ᵁ U i) (fun i => g.left.appLE (U i) _ le_rfl (s i))
    (fun x i => mem (stollCurvePoints C Y g x) i) ?_
  intro x i h
  exact (sectionValue_pullLE g.left (U i) (g.left ⁻¹ᵁ U i) le_rfl (s i) x.left h).trans
    (value (stollCurvePoints C Y g x) i h)

end Q484.Curve
