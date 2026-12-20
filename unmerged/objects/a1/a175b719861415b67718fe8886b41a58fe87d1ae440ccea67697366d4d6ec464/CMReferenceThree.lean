import Q484.Crystal.CM

namespace Q484.JointCrystal
open Q484.Crystal
variable {K ι : Type*} [Field K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem cmReferenceThree (k : Type*) [Field k] [Algebra k K]
    (B : M₂) (hd : B.det ≠ 0) (A X : ι → M₂)
    (ha : ∀ d i j, A d i j ∈ Set.range (algebraMap k K))
    (he : ∀ d, B * X d = A d * B) :
    ∃ u v w : K, ∀ d i j, X d i j ∈ IntermediateField.adjoin k ({u,v,w} : Set K) := by
  obtain ⟨r,s,hr,hs⟩ : ∃ r s : Fin 2, B r 0 ≠ 0 ∧ ∀ i, i = r ∨ i = s := by
    by_cases h : B 0 0 = 0
    · refine ⟨1,0,?_,by intro i; fin_cases i <;> decide⟩
      intro h'
      exact hd (by simp [Matrix.det_fin_two,h,h'])
    · exact ⟨0,1,h,by intro i; fin_cases i <;> decide⟩
  refine ⟨B s 0 / B r 0, B 0 1 / B r 0, B 1 1 / B r 0, ?_⟩
  let F := IntermediateField.adjoin k
    ({B s 0 / B r 0, B 0 1 / B r 0, B 1 1 / B r 0} : Set K)
  have first (i) : B i 0 / B r 0 ∈ F := by
    rcases hs i with e | e
    · rw [e,div_self hr]; exact F.one_mem
    · rw [e]; exact IntermediateField.subset_adjoin k _ (by simp)
  have incl : Subfield.closure ((F.toSubfield : Set K) ∪
      {B 0 1 / B r 0, B 1 1 / B r 0}) ≤ F.toSubfield := by
    apply Subfield.closure_le.mpr
    intro x hx
    rcases hx with h | h
    · exact h
    · change x ∈ F
      apply IntermediateField.subset_adjoin
      exact Set.mem_insert_of_mem _ h
  intro d i j
  have mem (a b) : A d a b ∈ F.toSubfield := by
    obtain ⟨x,hx⟩ := ha d a b
    rw [← hx]
    exact F.algebraMap_mem x
  have h := betti_two_generators F.toSubfield B r hr first hd (A d) (X d) mem (he d)
  change ∀ a b, X d a b ∈ Subfield.closure ((F.toSubfield : Set K) ∪
      {B 0 1 / B r 0, B 1 1 / B r 0}) at h
  exact incl (h i j)

#print axioms cmReferenceThree
end Q484.JointCrystal
