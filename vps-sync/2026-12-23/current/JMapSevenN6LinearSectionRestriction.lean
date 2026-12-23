import JMapSevenN6SectionRatioSystem
import JMapSevenN6SectionBasisBasicOpen
import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
noncomputable section
open scoped Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

variable {K I : Type} [Field K] (Y : Over (Spec (.of K))) (L : Y.left.Modules)

theorem n6SectionConstantRestrict (W : Y.left.Opens) (a : K) :
    Y.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
      (algebraMap K Γ(Y.left,⊤) a) = algebraMap K Γ(Y.left,W) a := by
  have e : ((Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ ⊤ (by simp)) ≫
      Y.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op =
      (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ W (by simp) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom e a

variable [Finite I] (t : I → Γ(L,⊤))

def n6LinearSection (c : I → K) : Γ(L,⊤) :=
  letI := Fintype.ofFinite I
  ∑ k, algebraMap K Γ(Y.left,⊤) (c k) • t k

theorem n6LinearSectionUnit (i : I) :
    n6LinearSection Y L t (fun k => if k = i then 1 else 0) = t i := by
  letI := Fintype.ofFinite I
  unfold n6LinearSection
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem n6LinearSectionRestriction (c : I → K) (j : I) :
    letI := Fintype.ofFinite I
    let D := n6SectionStalkOpen L (t j)
    let l := n6LinearSection Y L t c
    let a := ∑ k, algebraMap K Γ(Y.left,D) (c k) * n6SectionRatio L t j k
    (n6SectionBasisEquiv L (t j) D le_rfl).symm (n6SectionValue L l D) = a ∧
    a • n6SectionValue L (t j) D = n6SectionValue L l D ∧
    Y.left.basicOpen a = D ⊓ n6SectionStalkOpen L l := by
  letI := Fintype.ofFinite I
  let D := n6SectionStalkOpen L (t j)
  let l := n6LinearSection Y L t c
  let a := ∑ k, algebraMap K Γ(Y.left,D) (c k) * n6SectionRatio L t j k
  have mul (k : I) : n6SectionRatio L t j k • n6SectionValue L (t j) D =
      n6SectionValue L (t k) D := by
    exact (n6SectionBasisEquiv L (t j) D le_rfl).apply_symm_apply _
  have val : a • n6SectionValue L (t j) D = n6SectionValue L l D := by
    change (∑ k, algebraMap K Γ(Y.left,D) (c k) * n6SectionRatio L t j k) •
      n6SectionValue L (t j) D =
      L.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op
        (∑ k, algebraMap K Γ(Y.left,⊤) (c k) • t k)
    rw [Finset.sum_smul, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_smul, mul k, Scheme.Modules.map_smul, n6SectionConstantRestrict]
    rfl
  have coord : (n6SectionBasisEquiv L (t j) D le_rfl).symm (n6SectionValue L l D) = a := by
    apply (n6SectionBasisEquiv L (t j) D le_rfl).injective
    rw [LinearEquiv.apply_symm_apply, n6SectionBasisEquiv_apply, val]
  refine ⟨coord,val,?_⟩
  have basic := n6SectionBasisBasicOpen L l (t j) D le_rfl
  exact (congrArg (fun x : Γ(Y.left,D) => Y.left.basicOpen x) coord.symm).trans basic.symm

#print axioms n6LinearSectionUnit
#print axioms n6LinearSectionRestriction
end
end Q484.Projection
