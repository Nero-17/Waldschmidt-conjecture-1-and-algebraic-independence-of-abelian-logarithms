import Q484.Curve.SectionTwelveDivisorGenerationN7

namespace Q484.Curve

theorem sectionTwelveDivisorDenseN7 {X J : Type*} [AddCommGroup J] [TopologicalSpace J]
    (a : X → J) (o : X)
    (rep : ∀ z : J, ∃ d : X →₀ ℤ, d.sum (fun _ n => n) = 0 ∧
      d.sum (fun x n => n • a x) = z) :
    Dense (AddSubgroup.closure (Set.range fun z : X × X => a z.1 - a z.2) : Set J) := by
  have eq := sectionTwelveDivisorGenerationN7 a o rep
    (AddSubgroup.closure (Set.range fun z : X × X => a z.1 - a z.2))
    (fun x => AddSubgroup.subset_closure ⟨(x,o),rfl⟩)
  rw [eq]
  exact dense_univ

#print axioms sectionTwelveDivisorDenseN7
end Q484.Curve
