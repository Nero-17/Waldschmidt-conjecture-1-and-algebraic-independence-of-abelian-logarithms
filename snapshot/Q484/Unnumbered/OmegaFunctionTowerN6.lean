import Q484.Unnumbered.OmegaRegularDerivationN6
import Q484.Unnumbered.OmegaOpenInfiniteN6
import Q484.Curve.StollDualGeneric
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => AlgebraicClosure ℚ

theorem omegaFunctionTower (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    [Algebra Ω (powerBaseObject E).variety.left.functionField]
    (y : (powerBaseObject E).pointsOver (powerBaseObject E).variety.left.functionField)
    (hy : y.toMul.left = (powerBaseObject E).variety.left.fromSpecStalk
      (genericPoint (powerBaseObject E).variety.left)) :
    let C := (powerBaseObject E).variety
    Infinite (fieldSource Ω ⟶ C) ∧
    (∀ x : fieldSource Ω ⟶ C, IsScalarTower Ω (stollStalk C x) C.left.functionField) ∧
    Algebra.EssFiniteType Ω C.left.functionField := by
  intro C
  let F := C.left.functionField
  have hi := omegaOpenInfiniteN6 E c ⊤ ⟨genericPoint C.left,trivial⟩
  have hinf : Infinite (fieldSource Ω ⟶ C) := by
    exact Set.infinite_univ_iff.mp (hi.mono (Set.subset_univ _))
  have tower (x : fieldSource Ω ⟶ C) : IsScalarTower Ω (stollStalk C x) C.left.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    have h := (ambientEval (A := C) (L := F) ⊤ y.toMul trivial).commutes a
    change sectionValue ⊤ (algebraMap Ω Γ(C.left,⊤) a) y.toMul.left trivial = algebraMap Ω F a at h
    rw [hy] at h
    have hgen := stollGenericValue C ⊤ (algebraMap Ω Γ(C.left,⊤) a)
    rw [← h, hgen]
    rw [← C.left.algebraMap_germ_eq_germToFunctionField
      (show pointSupport C x ∈ (⊤ : C.left.Opens) from trivial)]
    have hh : C.hom.appLE ⊤ ⊤ (by simp) ≫ C.left.presheaf.germ ⊤ (pointSupport C x) trivial =
        C.hom.appTop ≫ C.left.presheaf.germ ⊤ (pointSupport C x) trivial := by
      simp only [Scheme.Hom.appLE,Category.assoc,TopCat.Presheaf.germ_res]
      rfl
    exact congrArg (algebraMap (stollStalk C x) C.left.functionField)
      (congrArg (fun u : Γ(Spec (.of Ω), ⊤) ⟶ Lie.localRing C x =>
        u ((Scheme.ΓSpecIso (.of Ω)).inv a)) hh)
  refine ⟨hinf,tower,?_⟩
  letI : ∀ x : fieldSource Ω ⟶ C, IsScalarTower Ω (stollStalk C x) C.left.functionField := tower
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint C.left ∈ (⊤ : C.left.Opens) from trivial)
  letI : Nonempty U := ⟨⟨_,hu⟩⟩
  obtain ⟨x,hx⟩ := stoll_open_point C (U := U) ⟨_,hu⟩
  letI : Algebra Γ(C.left,U) C.left.functionField := (C.left.germToFunctionField U).hom.toAlgebra
  letI : IsDomain Γ(C.left,U) := Function.Injective.isDomain
    (C.left.germToFunctionField U).hom (C.left.germToFunctionField_injective U)
  letI : IsFractionRing Γ(C.left,U) C.left.functionField := stollAffineFraction C.left U hU
  letI : IsScalarTower Ω Γ(C.left,U) C.left.functionField := stollAffineTower C U x hx
  letI : Algebra.FiniteType Ω Γ(C.left,U) := curve_section_finite U hU
  letI : Algebra.EssFiniteType Γ(C.left,U) C.left.functionField :=
    .of_isLocalization C.left.functionField (nonZeroDivisors Γ(C.left,U))
  exact .comp Ω Γ(C.left,U) C.left.functionField

#print axioms omegaFunctionTower
end Q484.Unnumbered
