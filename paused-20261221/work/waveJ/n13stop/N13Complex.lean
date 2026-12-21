import JYTreeComplex

namespace Q484.N13
open Filter

/-- For the chosen finite determining family, the same level works for
every complex parameter. The invariant subspace may vary with the level. -/
theorem eventual_complex_stability
    {V U : Type} [AddCommGroup V] [Module ℂ V]
    (T : U → Module.End ℂ V) (tests : Finset U)
    (W : ℕ → Submodule ℂ V)
    (determines : ∀ u, T u ∈ Submodule.span ℂ (T '' (tests : Set U)))
    (fixed : ∀ u ∈ tests, ∀ᶠ n in atTop, ∀ x ∈ W n, T u x ∈ W n) :
    ∀ᶠ n in atTop, ∀ u, ∀ x ∈ W n, T u x ∈ W n := by
  classical
  have simultaneous : ∀ᶠ n in atTop, ∀ u ∈ tests, ∀ x ∈ W n, T u x ∈ W n := by
    revert fixed
    clear determines
    induction tests using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro h
      filter_upwards [h a (Finset.mem_insert_self _ _),
        ih (fun u hu => h u (Finset.mem_insert_of_mem hu))] with n hn hs
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hn
      · exact hs u hu
  filter_upwards [simultaneous] with n hn
  intro u x hx
  let stable : Submodule ℂ (Module.End ℂ V) :=
    { carrier := {A | A x ∈ W n}
      zero_mem' := (W n).zero_mem
      add_mem' := fun hA hB => (W n).add_mem hA hB
      smul_mem' := fun c _ hA => (W n).smul_mem c hA }
  have inclusion : Submodule.span ℂ (T '' (tests : Set U)) ≤ stable := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact hn v hv x hx
  exact inclusion (determines u)

end Q484.N13
