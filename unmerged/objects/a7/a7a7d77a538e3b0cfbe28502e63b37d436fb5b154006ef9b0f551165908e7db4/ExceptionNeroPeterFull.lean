import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal
variable {K I : Type} [Field K] [Fintype I]

/-- All simultaneous matrix entries, including different degree labels, can be
prescribed by a single finite linear combination of group elements. -/
theorem exceptionNeroPeterFull (n : I → ℕ) (nodes : ∀ i, Fin (n i+1) ↪ K)
    (hb : ∀ i (d : ℕ), d ≤ n i → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0) :
    Submodule.span K (Set.range (fun M : I → NeroSL K =>
      fun a : ∀ i, NeroPeterIndex (n i) =>
        ∏ i, fourPeterEntry (M i).val (a i).1.val (a i).2.1.val (a i).2.2.val)) = ⊤ := by
  classical
  let J := ∀ i, NeroPeterIndex (n i)
  let T := fun M : I → NeroSL K => fun a : J =>
    ∏ i, fourPeterEntry (M i).val (a i).1.val (a i).2.1.val (a i).2.2.val
  let v := fun j k : J => if j = k then (1 : K) else 0
  have expand (x : J → K) : x = ∑ j, x j • v j := by
    funext k
    simp [Finset.sum_apply, v]
  have hu := exceptionNeroPeterUnits n nodes hb (Function.Embedding.refl J) T v
    (fun M => expand (T M))
  apply top_unique
  intro x _
  rw [expand x]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)

#print axioms exceptionNeroPeterFull
end Q484.Crystal
