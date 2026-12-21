import JATreeConstant

namespace Q484.Curve

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem tree_surjective_of_infinite_closed_image (f : X → Y)
    (hclosed : IsClosed (Set.range f))
    (hfinite : ∀ s : Set Y, IsClosed s → s ≠ Set.univ → s.Finite)
    (hinf : (Set.range f).Infinite) : Function.Surjective f := by
  apply Set.range_eq_univ.mp
  by_contra h
  exact hinf (hfinite _ hclosed h)

theorem tree_curve_dichotomy [PreirreducibleSpace X] [T1Space Y]
    (f : X → Y) (o : X) (hc : Continuous f) (hclosed : IsClosed (Set.range f))
    (hfinite : ∀ s : Set Y, IsClosed s → s ≠ Set.univ → s.Finite) :
    (∀ x, f x = f o) ∨ Function.Surjective f := by
  by_cases h : (Set.range f).Finite
  · exact Or.inl (fun x => tree_constant_of_finite_image f hc h x o)
  · exact Or.inr (tree_surjective_of_infinite_closed_image f hclosed hfinite h)

theorem tree_curve_dichotomy_closed_map [PreirreducibleSpace X] [T1Space Y]
    (f : X → Y) (o : X) (hc : Continuous f) (hclosed : IsClosedMap f)
    (hfinite : ∀ s : Set Y, IsClosed s → s ≠ Set.univ → s.Finite) :
    (∀ x, f x = f o) ∨ Function.Surjective f :=
  tree_curve_dichotomy f o hc (by
    simpa only [Set.image_univ] using hclosed Set.univ isClosed_univ) hfinite

end Q484.Curve
