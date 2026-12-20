import Q484.Crystal.ExceptionNeroPeterAll
import Q484.Crystal.ExceptionNeroProduct
import Q484.Crystal.ExceptionFourGroupUnit

namespace Q484.Crystal
variable {K I : Type} [Field K] [Fintype I]

abbrev NeroPeterIndex (n : ℕ) :=
  Σ d : Fin (n+1), Fin (d.val+1) × Fin (d.val+1)

abbrev NeroSL (K : Type) [Field K] :=
  {M : Matrix (Fin 2) (Fin 2) K // M.det = 1}

theorem exceptionNeroPeterProduct (n : I → ℕ)
    (nodes : ∀ i, Fin (n i+1) ↪ K)
    (hb : ∀ i (d : ℕ), d ≤ n i → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0) :
    LinearIndependent K (fun a : ∀ i, NeroPeterIndex (n i) =>
      fun M : I → NeroSL K =>
        ∏ i, fourPeterEntry (M i).val (a i).1.val (a i).2.1.val (a i).2.2.val) := by
  exact exceptionNeroProduct (A := fun i => NeroPeterIndex (n i)) (B := fun _ => NeroSL K)
    (fun i a M => fourPeterEntry M.val a.1.val a.2.1.val a.2.2.val)
    (fun i => exceptionNeroPeterAll (nodes i) (hb i))

/-- The same group-algebra combination acts on every multiplicity copy.
An injective list of type and matrix-entry labels avoids duplicating types. -/
theorem exceptionNeroPeterUnits {J V : Type} [Fintype J] [AddCommGroup V] [Module K V]
    (n : I → ℕ) (nodes : ∀ i, Fin (n i+1) ↪ K)
    (hb : ∀ i (d : ℕ), d ≤ n i → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0)
    (label : J ↪ (∀ i, NeroPeterIndex (n i)))
    (T : (I → NeroSL K) → V) (v : J → V)
    (h : ∀ M, T M = ∑ j, (∏ i, fourPeterEntry (M i).val (label j i).1.val
      (label j i).2.1.val (label j i).2.2.val) • v j) :
    ∀ j, v j ∈ Submodule.span K (Set.range T) := by
  apply exceptionFourSeparate _ ((exceptionNeroPeterProduct n nodes hb).comp label label.injective)
  intro M
  exact (h M) ▸ (show T M ∈ Submodule.span K (Set.range T) from
    Submodule.subset_span ⟨M,rfl⟩)

#print axioms exceptionNeroPeterUnits
end Q484.Crystal
