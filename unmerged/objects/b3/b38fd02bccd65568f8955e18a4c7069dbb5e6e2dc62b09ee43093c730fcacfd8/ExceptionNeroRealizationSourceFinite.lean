import Q484.JointCrystal.CurveFieldBudget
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

theorem sourceFiniteKernel {K L J : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [Fintype J] (H : J → Subgroup (L ≃ₐ[K] L)) [∀ a, (H a).Normal]
    (C : Subgroup (L ≃ₐ[K] L)) [C.Normal] (n b : ℕ)
    (hc : let F := IntermediateField.fixedField C
      FiniteDimensional K F ∧ Normal K F ∧ F.fixingSubgroup = C ∧ Module.finrank K F ≤ n ^ b)
    (ha : ∀ a, let F := IntermediateField.fixedField (H a)
      FiniteDimensional K F ∧ Normal K F ∧ F.fixingSubgroup = H a ∧ Module.finrank K F ≤ n ^ 4) :
    let G := C ⊓ ⨅ a, H a
    let F := IntermediateField.fixedField G
    FiniteDimensional K F ∧ Normal K F ∧ F.fixingSubgroup = G ∧
      Module.finrank K F ≤ n ^ (b + 4 * Fintype.card J) := by
  classical
  have aux (s : Finset J) :
      let G := C ⊓ ⨅ a ∈ s, H a
      let F := IntermediateField.fixedField G
      FiniteDimensional K F ∧ Normal K F ∧ F.fixingSubgroup = G ∧
        Module.finrank K F ≤ n ^ (b + 4 * s.card) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : C ⊓ (⨅ a ∈ (∅ : Finset J), H a) = C := by simp
      rw [he]
      simpa using hc
    | @insert a s hx ih =>
      have h : C ⊓ (⨅ i ∈ insert a s, H i) = (C ⊓ ⨅ i ∈ s, H i) ⊓ H a := by
        rw [Finset.iInf_insert]
        ac_rfl
      rw [h]
      simp only [Finset.card_insert_of_notMem hx,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
      haveI : (C ⊓ ⨅ i ∈ s, H i).Normal := by
        constructor
        intro g hg t
        refine ⟨Subgroup.Normal.conj_mem (inferInstance : C.Normal) g hg.1 t,?_⟩
        simp only [Subgroup.mem_iInf]
        intro i hi
        exact Subgroup.Normal.conj_mem (inferInstance : (H i).Normal) g
          ((Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg.2 i)) hi) t
      exact curve_kernel_budget (N := n) (a := b + 4 * s.card) (b := 4)
        (C ⊓ ⨅ i ∈ s, H i) (H a) ih (ha a)
  have e : C ⊓ (⨅ a ∈ (Finset.univ : Finset J), H a) = C ⊓ ⨅ a, H a := by simp
  have hh := aux Finset.univ
  rw [e] at hh
  simpa using hh

#print axioms sourceFiniteKernel
end Q484.Crystal.NeroFirstCopy


