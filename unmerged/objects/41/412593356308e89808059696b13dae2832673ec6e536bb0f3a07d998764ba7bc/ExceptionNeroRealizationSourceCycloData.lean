import Q484.Crystal.ExceptionNeroRealizationSourceCyclo

namespace Q484.Crystal
open Q484.Division
variable (K L : Type) [Field K] [Field L] [Algebra K L]

theorem sourceCycloData [NumberField K] [CharZero L] [IsAlgClosed L] [IsGalois K L]
    (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) :
    let F := IntermediateField.fixedField (neroCycloKernel K L n)
    ∃ _nf : NumberField F, IsGalois K F ∧ F.fixingSubgroup = neroCycloKernel K L n ∧
      unramifiedOutside K F (S ∪ n.primeFactors) := by
  let F := IntermediateField.fixedField (neroCycloKernel K L n)
  obtain ⟨hf, hg, he, _⟩ := neroCycloField K L (Nat.pos_of_ne_zero hn)
  letI : FiniteDimensional K F := hf
  letI : Normal K F := hg
  letI : NumberField F := by
    have : FiniteDimensional ℚ F := Module.Finite.trans K F
    constructor <;> infer_instance
  letI : IsGalois K F := by constructor <;> infer_instance
  refine ⟨inferInstance, inferInstance, he, ?_⟩
  intro q hq hS
  exact neroCycloUnramified K L (Nat.pos_of_ne_zero hn) F rfl q hq
    (fun h => hS (Finset.mem_union_right _ h))

theorem sourceRootDescent (n : ℕ) (G : Subgroup (L ≃ₐ[K] L))
    (hle : G ≤ neroCycloKernel K L n) (t : Lˣ) (ht : t ^ n = 1) :
    ∃ u : (IntermediateField.fixedField G)ˣ,
      Units.map (algebraMap (IntermediateField.fixedField G) L).toMonoidHom u = t := by
  have hp : (t : L) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ht]
    rfl
  have hm : (t : L) ∈ IntermediateField.fixedField G :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => hle hσ _ hp
  let x : IntermediateField.fixedField G := ⟨t, hm⟩
  have hx : x ≠ 0 := fun h => t.ne_zero (congrArg Subtype.val h)
  exact ⟨Units.mk0 x hx, Units.ext rfl⟩

#print axioms sourceCycloData
#print axioms sourceRootDescent
end Q484.Crystal
