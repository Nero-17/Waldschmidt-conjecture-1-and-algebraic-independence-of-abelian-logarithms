import Q484.Crystal.CM

namespace Q484.JointCrystal
open Q484.Crystal
variable {k K ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- AF Definition 5.3 in the matrix-unit basis of End(H¹).
The hypothesis on all periods is the disputed Example 7.1 only for
the CM field ℚ(√−3) at 3, and is never used in the general bound. -/
theorem cmReferenceAF (k : Type) [Field k] [Algebra k K]
    {Z : Type} (realize : Z → M₂)
    (periods : ∀ z : Z, ∀ ξ : Matrix (Fin 2) (Fin 2) k,
      (∑ i, ∑ j, algebraMap k K (ξ i j) * realize z i j) ∈ (⊥ : IntermediateField k K))
    (cycle : ι → Z) (A : ι → M₂) (compat : ∀ d, A d = realize (cycle d)) :
    ∀ d i j, A d i j ∈ (⊥ : IntermediateField k K) := by
  intro d i j
  rw [compat d]
  have h := periods (cycle d) (Matrix.single i j 1)
  fin_cases i <;> fin_cases j <;> simpa [Matrix.single_apply] using h

theorem cmReferenceGenerator (F : IntermediateField k K) (J : M₂) {a b q : K}
    (hab : a ≠ b) (swap : J * !![a, 0; 0, b] = !![b, 0; 0, a] * J)
    (hq : q ∈ (⊥ : IntermediateField k K)) (hn : q ≠ 0) (hs : J * J = q • (1 : M₂))
    (A : ι → M₂)
    (generated : ∀ d, A d ∈ Subring.closure (insert J
      (cmMatrices (⊥ : IntermediateField k K).toSubfield : Set M₂))) :
    ∀ d i j, A d i j ∈ F ⊔ IntermediateField.adjoin k {J 0 1} := by
  let D := F ⊔ IntermediateField.adjoin k {J 0 1}
  let C := (⊥ : IntermediateField k K).toSubfield
  have le : Subfield.closure ((C : Set K) ∪ {J 0 1}) ≤ D.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro x (hx|hx)
    · exact (show (⊥ : IntermediateField k K) ≤ D from bot_le) hx
    · exact (show IntermediateField.adjoin k {J 0 1} ≤ D from le_sup_right)
        (IntermediateField.subset_adjoin k _ hx)
  exact fun d i j => le (cm_single_generator C J hab swap hq hn hs (generated d) i j)

#print axioms cmReferenceAF
#print axioms cmReferenceGenerator
end Q484.JointCrystal

