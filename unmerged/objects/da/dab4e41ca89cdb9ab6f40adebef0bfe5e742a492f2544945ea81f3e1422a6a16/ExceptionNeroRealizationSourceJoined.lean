import Q484.Crystal.ExceptionNeroRealizationSourceInertia
import Q484.Crystal.ExceptionNeroRealizationSourceOriented
import Q484.Crystal.ExceptionNeroRealizationSourceFactors
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem sourceJoinedUnramified {K L J : Type} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsGalois K L]
    (H : J → Subgroup (L ≃ₐ[K] L)) (C : Subgroup (L ≃ₐ[K] L)) (T : Finset ℕ)
    (each : ∀ a, let F := IntermediateField.fixedField (H a)
      ∃ _nf : NumberField F, IsGalois K F ∧ F.fixingSubgroup = H a ∧ unramifiedOutside K F T)
    (hc : let F := IntermediateField.fixedField C
      ∃ _nf : NumberField F, IsGalois K F ∧ F.fixingSubgroup = C ∧ unramifiedOutside K F T)
    (D : IntermediateField K L) [NumberField D] [IsGalois K D]
    (he : D = IntermediateField.fixedField (C ⊓ ⨅ a, H a)) :
    unramifiedOutside K D T := by
  let G : Option J → Subgroup (L ≃ₐ[K] L) := fun a => a.elim C H
  have eq : C ⊓ (⨅ a, H a) = ⨅ a, G a := by
    apply le_antisymm
    · refine le_iInf ?_
      rintro (_ | a)
      · exact inf_le_left
      · exact inf_le_right.trans (iInf_le H a)
    · exact le_inf (iInf_le G none) (le_iInf fun a => iInf_le G (some a))
  rw [eq] at he
  apply sourceIntersectionUnramified G T _ D he
  rintro (_ | a)
  · exact hc
  · exact each a

#print axioms sourceJoinedUnramified
end Q484.Crystal.NeroFirstCopy
