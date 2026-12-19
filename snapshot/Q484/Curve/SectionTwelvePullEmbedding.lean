import Q484.Curve.SectionTwelvePullBasis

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

open Q484.Rank
/-- Direct interface with the chart and divisor supplied by sectionTwelveTwo.
The same open cover works for every coordinate hyperplane. -/
theorem sectionTwelvePullEmbedding
    (A Y : AbelianVariety k) (f : C ⟶ A.variety) (q : A.variety ⟶ Y.variety) [IsMonHom q]
    (emptySection : ∃ D, stollSections C π irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C π irr D ≠ ⊥)
    {J : Type} (V : Y.points → J → k) (w : J → F)
    (chart : ∀ x i, V (mapPoints A Y q (stollCurvePoints C A f x)) i ≠ 0 → w i ≠ 0 ∧ ∀ j, ∃ u : stollStalk C x,
      algebraMap (stollStalk C x) F u = w j / w i ∧ stollResidue C x u = V (mapPoints A Y q (stollCurvePoints C A f x)) j / V (mapPoints A Y q (stollCurvePoints C A f x)) i)
    (R : Pts →₀ ℤ)
    (frame : ∀ x, ∃ i, V (mapPoints A Y q (stollCurvePoints C A f x)) i ≠ 0 ∧ ∃ h : w i ≠ 0,
      R x = divC (Units.mk0 (w i) h)⁻¹ x)
    (emb : stollProjectiveEmbedding Y V) :
    ∃ (U : J → Y.variety.left.Opens) (r : ∀ i, J → Γ(Y.variety.left,U i)),
      (⨆ i, U i) = ⊤ ∧
      (∀ (y : Y.points) i, pointSupport Y.variety y.toMul ∈ U i ↔ V y i ≠ 0) ∧
      (∀ (y : Y.points) i (h : pointSupport Y.variety y.toMul ∈ U i) a,
        sectionValue (U i) (r i a) y.toMul.left h = V y a / V y i) ∧
      (∃ a x, V (stollCurvePoints C Y (f ≫ q) x) a ≠ 0) ∧
      ∀ a, (∃ x, V (stollCurvePoints C Y (f ≫ q) x) a ≠ 0) →
    ∃ E : Pts →₀ ℤ, stollDegree E = stollDegree R ∧
      ∀ (x : Pts) (i : J) (h : pointSupport C x ∈ (f ≫ q).left ⁻¹ᵁ U i),
        ∃ (n : ℕ) (u : (stollStalk C x)ˣ), E x = n ∧
          C.left.presheaf.germ ((f ≫ q).left ⁻¹ᵁ U i) _ h
            ((f ≫ q).left.appLE (U i) _ le_rfl (r i a)) = u.val * π x ^ n := by
  obtain ⟨nz,_,U,cover,hu⟩ := emb
  choose r hr hv using fun i => (hu i).2.2
  refine ⟨U,r,cover,fun y i => (hu i).2.1 y,fun y i h => hv i y h,?_,?_⟩
  · obtain ⟨x,_⟩ := stoll_open_point C (U := ⊤) (by exact Set.univ_nonempty)
    obtain ⟨a,ha,_⟩ := frame x
    refine ⟨a,x,?_⟩
    have eq : mapPoints A Y q (stollCurvePoints C A f x) = stollCurvePoints C Y (f ≫ q) x := by
      apply Additive.toMul.injective
      exact Category.assoc x f q
    rwa [← eq]
  intro a ha
  have eq (x : Pts) : mapPoints A Y q (stollCurvePoints C A f x) = stollCurvePoints C Y (f ≫ q) x := by
    apply Additive.toMul.injective
    exact Category.assoc x f q
  simp only [eq] at chart frame
  exact sectionTwelvePullBasis C hxC π irr Y (f ≫ q) emptySection existsSection V w chart R frame a ha
    U (fun i => r i a) (fun y i => (hu i).2.1 y) (fun y i h => hv i y h a)

end Q484.Curve
