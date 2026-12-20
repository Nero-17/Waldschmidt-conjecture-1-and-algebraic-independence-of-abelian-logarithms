import Mathlib
namespace Q484.Crystal

/-- Compress complete physical rows by a basis of their joint grid values.
The right inputs of each retained row remain unrestricted. -/
theorem exceptionNeroGridCompress {K H R B : Type} [Field K] [Fintype H]
    (T : R → B → H → K) :
    ∃ (n : ℕ) (row : Fin n → R), n ≤ Fintype.card H ∧
      Submodule.span K (Set.range fun p : Fin n × B => T (row p.1) p.2) =
      Submodule.span K (Set.range fun p : R × B => T p.1 p.2) := by
  classical
  let v : R × B → H → K := fun p => T p.1 p.2
  obtain ⟨J,a,_,hs,hi⟩ := exists_linearIndependent' K v
  letI : Finite J := hi.finite
  letI := Fintype.ofFinite J
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,fun i => (a (e i)).1,?_,?_⟩
  · simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,b⟩,rfl⟩
    exact Submodule.subset_span ⟨((a (e i)).1,b),rfl⟩
  · change Submodule.span K (Set.range v) ≤ _
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact Submodule.subset_span ⟨(i,(a (e i)).2),rfl⟩

#print axioms exceptionNeroGridCompress
end Q484.Crystal
