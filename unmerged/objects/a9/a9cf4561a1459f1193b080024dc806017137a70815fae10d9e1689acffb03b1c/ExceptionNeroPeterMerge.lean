import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal
variable {K I : Type} [Field K] [Fintype I]

open Classical in
/-- Repeated labels are read together, including when the vectors live in
different summands of a common multiplicity space. -/
theorem exceptionNeroPeterMerge {J V : Type} [Fintype J] [AddCommGroup V] [Module K V]
    (n : I → ℕ) (nodes : ∀ i, Fin (n i+1) ↪ K)
    (hb : ∀ i (d : ℕ), d ≤ n i → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0)
    (label : J → (∀ i, NeroPeterIndex (n i)))
    (T : (I → NeroSL K) → V) (v : J → V)
    (h : ∀ M, T M = ∑ j, (∏ i, fourPeterEntry (M i).val (label j i).1.val
      (label j i).2.1.val (label j i).2.2.val) • v j) :
    ∀ a, (∑ j ∈ Finset.univ.filter (fun j => label j = a), v j) ∈
      Submodule.span K (Set.range T) := by
  classical
  let A := ∀ i, NeroPeterIndex (n i)
  let w : A → V := fun a => ∑ j ∈ Finset.univ.filter (fun j => label j = a), v j
  refine exceptionNeroPeterUnits n nodes hb (Function.Embedding.refl A) T w ?_
  intro M
  rw [h]
  simp only [w, Finset.smul_sum, Finset.sum_filter, Function.Embedding.refl_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  exact Finset.sum_congr rfl fun j _ => by simp <;> rfl

#print axioms exceptionNeroPeterMerge
end Q484.Crystal

