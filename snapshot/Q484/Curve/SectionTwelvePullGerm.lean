import Q484.Curve.StollChart
import Q484.Curve.StollProductFormula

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

/-- A rational function regular at the closed points of an open, with the
same residues as a regular section, agrees with that section in each stalk. -/
theorem sectionTwelvePullGerm (U : C.left.Opens) (s : Γ(C.left,U)) (a : F)
    (res : ∀ (y : Pts) (h : pointSupport C y ∈ U), ∃ u : stollStalk C y,
      algebraMap (stollStalk C y) F u = a ∧ stollResidue C y u = sectionValue U s y.left h)
    (x : Pts) (hx : pointSupport C x ∈ U) :
    algebraMap (stollStalk C x) F (C.left.presheaf.germ U _ hx s) = a := by
  obtain ⟨V,hV,t,ht⟩ := C.left.presheaf.exists_germ_eq (x := genericPoint C.left) a
  letI : Nonempty V := ⟨⟨_,hV⟩⟩
  letI : Nonempty U := ⟨⟨_,hx⟩⟩
  let W := U ⊓ V
  have left : W ≤ U := inf_le_left
  have right : W ≤ V := inf_le_right
  obtain ⟨z,hz⟩ := stoll_open_point C (U := W)
    (nonempty_preirreducible_inter U.isOpen V.isOpen ⟨_,hx⟩ ⟨_,hV⟩)
  have eq : C.left.presheaf.map (homOfLE left).op s = C.left.presheaf.map (homOfLE right).op t := by
    apply stoll_section_ext C
    intro y hy
    rw [sectionValue_restrict C y left,sectionValue_restrict C y right]
    obtain ⟨u,hu,hres⟩ := res y (left hy)
    have he : u = C.left.presheaf.germ V _ (right hy) t := by
      apply IsFractionRing.injective (stollStalk C y) F
      exact hu.trans ((C.left.algebraMap_germ_eq_germToFunctionField (right hy) t).trans ht).symm
    rw [← hres,he]
    exact stoll_augmentation_section (A := C) (e := y) V (right hy) t
  have he := congrArg (C.left.presheaf.germ W (pointSupport C z) hz) eq
  rw [C.left.presheaf.germ_res_apply,C.left.presheaf.germ_res_apply] at he
  have hf := congrArg (algebraMap (stollStalk C z) F) he
  simp only [Scheme.algebraMap_germ_eq_germToFunctionField] at hf
  exact (C.left.algebraMap_germ_eq_germToFunctionField hx s).trans (hf.trans ht)

end Q484.Curve
