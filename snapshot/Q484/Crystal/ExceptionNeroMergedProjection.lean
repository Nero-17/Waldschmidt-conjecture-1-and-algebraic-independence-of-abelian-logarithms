import Q484.Crystal.ExceptionNeroPeterMerge

namespace Q484.Crystal

variable {K I J V : Type} [Field K] [Fintype I] [Fintype J] [AddCommGroup V] [Module K V]

theorem exceptionNeroMergedSum {A : Type} [Fintype A] [DecidableEq A]
    (W : Submodule K V) (label : J → A) (v : J → V)
    (h : ∀ a, (∑ j ∈ Finset.univ.filter (fun j => label j = a), v j) ∈ W)
    (c : A → K) : (∑ j, c (label j) • v j) ∈ W := by
  have hz : (∑ a, c a • ∑ j ∈ Finset.univ.filter (fun j => label j = a), v j) ∈ W :=
    W.sum_mem fun a _ => W.smul_mem (c a) (h a)
  simp only [Finset.smul_sum, Finset.sum_filter] at hz
  rw [Finset.sum_comm] at hz
  simpa using hz

/-- Coefficients are shared by every copy of a matrix unit. -/
theorem exceptionNeroMergedProjection
    (n : I → ℕ) (nodes : ∀ i, Fin (n i+1) ↪ K)
    (hb : ∀ i (d : ℕ), d ≤ n i → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0)
    (label : J → (∀ i, NeroPeterIndex (n i)))
    (W : Submodule K V) (T : (I → NeroSL K) → Module.End K V) (v : J → Module.End K V)
    (hT : ∀ M x, x ∈ W → T M x ∈ W)
    (h : ∀ M x, T M x = ∑ j, (∏ i, fourPeterEntry (M i).val (label j i).1.val
      (label j i).2.1.val (label j i).2.2.val) • v j x)
    (c : (∀ i, NeroPeterIndex (n i)) → K) (x : V) (hx : x ∈ W) :
    (∑ j, c (label j) • v j x) ∈ W := by
  classical
  have hs : Submodule.span K (Set.range (fun M => T M x)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M,rfl⟩
    exact hT M x hx
  refine exceptionNeroMergedSum W label (fun j => v j x) ?_ c
  intro a
  exact hs (exceptionNeroPeterMerge n nodes hb label (fun M => T M x)
    (fun j => v j x) (fun M => h M x) a)

/-- A separate copy requires a map preserving the subspace and selecting
that copy on its label fiber. -/
theorem exceptionNeroMergedCopy {A : Type} [DecidableEq A]
    (W : Submodule K V) (label : J → A) (v : J → V) (j : J)
    (h : (∑ k ∈ Finset.univ.filter (fun k => label k = label j), v k) ∈ W)
    (π : Module.End K V) (stable : ∀ z ∈ W, π z ∈ W)
    (keep : π (v j) = v j)
    (kill : ∀ k, label k = label j → k ≠ j → π (v k) = 0) : v j ∈ W := by
  have hz := stable _ h
  rw [map_sum, Finset.sum_eq_single_of_mem j (by simp), keep] at hz
  · exact hz
  · exact fun k hk hne => kill k (Finset.mem_filter.mp hk).2 hne

#print axioms exceptionNeroMergedProjection
#print axioms exceptionNeroMergedCopy
end Q484.Crystal
