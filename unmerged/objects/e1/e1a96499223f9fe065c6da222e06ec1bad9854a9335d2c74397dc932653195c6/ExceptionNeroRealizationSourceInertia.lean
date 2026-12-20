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

theorem sourceIntersectionUnramified {K L J : Type} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsGalois K L]
    (H : J → Subgroup (L ≃ₐ[K] L)) (T : Finset ℕ)
    (each : ∀ a, let F := IntermediateField.fixedField (H a)
      ∃ _nf : NumberField F, IsGalois K F ∧ F.fixingSubgroup = H a ∧ unramifiedOutside K F T)
    (D : IntermediateField K L) [NumberField D] [IsGalois K D]
    (he : D = IntermediateField.fixedField (⨅ a, H a)) :
    unramifiedOutside K D T := by
  apply unramifiedOutside_of_inertia
  intro q hq hqT v hv hvq w hw hwv gal hgal
  have hm : gal.liftNormal L ∈ ⨅ a, H a := by
    rw [Subgroup.mem_iInf]
    intro a
    obtain ⟨nf,galois,hf,hu⟩ := each a
    have hle : IntermediateField.fixedField (H a) ≤ D := by
      rw [he]
      intro x hx
      apply (IntermediateField.mem_fixedField_iff _ x).mpr
      intro τ hτ
      exact (IntermediateField.mem_fixedField_iff _ x).mp hx τ ((iInf_le H a) hτ)
    rw [← hf]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      (lift_fixes_unramified _ D hle T hu q hq hqT v hv hvq w hw hwv gal hgal)
  intro y
  have hy : (y : L) ∈ IntermediateField.fixedField (⨅ a, H a) := he ▸ y.property
  have eq := (IntermediateField.mem_fixedField_iff _ (y : L)).mp hy _ hm
  apply Subtype.ext
  exact (gal.liftNormal_commutes L y).symm.trans eq

end Q484.Crystal.NeroFirstCopy
