import Q484.Crystal.CM

namespace Q484.JointCrystal
open Q484.Crystal

theorem cmReferenceBetti (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K]
    (B : Matrix (Fin 2) (Fin 2) K) (hd : B.det ≠ 0) (c : K) (hc : c ≠ 0)
    (a : Fin 2 → K) (ha : ∀ i, a i ∈ (⊥ : IntermediateField k K))
    (hcol : ∀ i, B i 0 = c * a i) (A X : ι → Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ d i j, A d i j ∈ (⊥ : IntermediateField k K))
    (he : ∀ d, B * X d = A d * B) :
    ∃ u v : K, ∀ d i j, X d i j ∈ IntermediateField.adjoin k {u,v} := by
  obtain ⟨r, hr⟩ : ∃ r, B r 0 ≠ 0 := by
    by_contra! hn
    exact hd (by simp [Matrix.det_fin_two, hn])
  let F := (⊥ : IntermediateField k K).toSubfield
  have hl : ∀ i, B i 0 / B r 0 ∈ F := by
    intro i
    rw [hcol i, hcol r, mul_div_mul_left _ _ hc]
    exact F.div_mem (ha i) (ha r)
  let S : Set K := {B 0 1 / B r 0, B 1 1 / B r 0}
  have incl : Subfield.closure ((F : Set K) ∪ S) ≤
      (IntermediateField.adjoin k S).toSubfield := by
    apply Subfield.closure_le.mpr
    rintro z (hz | hz)
    · exact (show (⊥ : IntermediateField k K) ≤ IntermediateField.adjoin k S from bot_le) hz
    · exact IntermediateField.subset_adjoin k S hz
  refine ⟨B 0 1 / B r 0, B 1 1 / B r 0, ?_⟩
  intro d i j
  have hm : ∀ i j, X d i j ∈ Subfield.closure ((F : Set K) ∪ S) :=
    betti_two_generators F B r hr hl hd (A d) (X d) (hA d) (he d)
  exact incl (hm i j)

#print axioms cmReferenceBetti
end Q484.JointCrystal
