import Q484.Unnumbered.OmegaExactAffineN6
import Q484.Unnumbered.OmegaExactDerivationN6
import Q484.Unnumbered.OmegaRegularDerivationN6
import Q484.Unnumbered.OmegaShiftDerivativeN6
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] Lie.localAlgebra
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true

theorem omegaJointAnchorN6 [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E) [IsIntegral (powerBaseObject E).variety.left]
    [Algebra Ω (powerBaseObject E).variety.left.functionField]
    [Algebra.EssFiniteType Ω (powerBaseObject E).variety.left.functionField]
    [∀ x : fieldSource Ω ⟶ (powerBaseObject E).variety, IsScalarTower Ω
      (stollStalk (powerBaseObject E).variety x) (powerBaseObject E).variety.left.functionField]
    (dim : topologicalKrullDim (powerBaseObject E).variety.left ≤ 1) :
    let A := powerBaseObject E
    ∃ (U : A.variety.left.Opens) (_ : genericPoint A.variety.left ∈ U)
      (x y : Γ(A.variety.left,U)),
      (∀ (u : A.points) (hu : pointSupport A.variety u.toMul ∈ U),
        let a := sectionValue U x u.toMul.left hu
        let b := sectionValue U y u.toMul.left hu
        b ≠ 0 ∧ ∃ h : (descentCurve Ω).Nonsingular a b,
          c.coordinates.t Ω ((extendedPoints E).symm u) = .some a b h) ∧
      ∃ (a : A.points) (_ : pointSupport A.variety a.toMul ∈ U)
        (ho : pointSupport A.variety A.origin ∈ (pointTranslation a).left ⁻¹ᵁ U)
        (v : lieSpace A.variety A.origin),
        germDifferential A.variety A.origin (A.variety.left.presheaf.germ _ _ ho
          ((pointTranslation a).left.app U x)) v = 1 := by
  intro A
  obtain ⟨U,hu,x,y,h⟩ := omegaExactAffineN6 E c
  letI : Nonempty U := ⟨⟨_,hu⟩⟩
  obtain ⟨δ,hδ⟩ := omegaExactDerivationN6 E c U x (fun u hv => ⟨_,(h u hv).2⟩)
  letI : Infinite A.points := by
    by_contra! hf
    exact (omegaOpenInfiniteN6 E c U ⟨_,hu⟩) (Set.toFinite _)
  letI : Infinite (fieldSource Ω ⟶ A.variety) := Infinite.of_injective
    (fun z : A.points => z.toMul) Additive.toMul.injective
  obtain ⟨a,ha,D,_,hd,_⟩ := omegaRegularDerivation A.variety dim U x δ hδ ∅ Set.finite_empty
  exact ⟨U,hu,x,y,h,Additive.ofMul a,ha,omegaShiftDerivativeN6 A (Additive.ofMul a) U ha x D hd⟩

#print axioms omegaJointAnchorN6
end Q484.Unnumbered
