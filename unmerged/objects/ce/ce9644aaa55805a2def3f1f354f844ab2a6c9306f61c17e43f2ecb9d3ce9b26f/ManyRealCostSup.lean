import Q484.JointCrystal.ManyRealCostTorsion

namespace Q484.JointCrystal
open Q484.Division IntermediateField

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]

theorem many_real_cost_sup (D A : IntermediateField K L) [NumberField D] [NumberField A]
    [IsGalois K D] [IsGalois K A] (T : Finset ℕ)
    (hD : unramifiedOutside K D T) (hA : unramifiedOutside K A T) :
    let M := D ⊔ A
    ∀ [NumberField M] [IsGalois K M], unramifiedOutside K M T := by
  intro M _ _
  apply unramifiedOutside_of_inertia
  intro q hq hs v hv hvq w hw hwv τ hτ y
  let g := τ.liftNormal L
  have hd : g ∈ D.fixingSubgroup := (mem_fixingSubgroup_iff _ _).mpr
    (lift_fixes_unramified D M le_sup_left T hD q hq hs v hv hvq w hw hwv τ hτ)
  have ha : g ∈ A.fixingSubgroup := (mem_fixingSubgroup_iff _ _).mpr
    (lift_fixes_unramified A M le_sup_right T hA q hq hs v hv hvq w hw hwv τ hτ)
  have incl : M ≤ IntermediateField.fixedField (D.fixingSubgroup ⊓ A.fixingSubgroup) := by
    apply sup_le
    · intro x hx
      exact (mem_fixedField_iff _ _).mpr fun f hf => (mem_fixingSubgroup_iff _ _).mp hf.1 x hx
    · intro x hx
      exact (mem_fixedField_iff _ _).mpr fun f hf => (mem_fixingSubgroup_iff _ _).mp hf.2 x hx
  apply (algebraMap M L).injective
  rw [← AlgEquiv.liftNormal_commutes]
  exact (mem_fixedField_iff _ _).mp (incl y.property) g ⟨hd,ha⟩

end Q484.JointCrystal
