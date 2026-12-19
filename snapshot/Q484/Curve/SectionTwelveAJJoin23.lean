import Q484.Curve.SectionTwelveDivisorJoin23

namespace Q484.Curve

/-- The based Abel–Jacobi formula is needed only on geometric points.
The map and divisor class comparison refer to the same Jacobian. -/
theorem sectionTwelveAJJoin23 {X J : Type*} [AddCommGroup J] [TopologicalSpace J]
    (a : X → J) (o : X) (D : AddSubgroup (X →₀ ℤ))
    (degree : ∀ d, d ∈ D ↔ d.sum (fun _ n => n) = 0)
    (principal : AddSubgroup D) (e : (D ⧸ principal) ≃+ J)
    (delta : X → D)
    (points : ∀ x, (delta x).val = Finsupp.single x 1 - Finsupp.single o 1)
    (based : ∀ x, a x = e (QuotientAddGroup.mk (delta x))) :
    a o = 0 ∧
    Dense (AddSubgroup.closure (Set.range fun z : X × X => a z.1 - a z.2) : Set J) := by
  have h : delta o = 0 := Subtype.ext ((points o).trans (sub_self _))
  have base : a o = 0 := by
    rw [based o, h]
    change e ((QuotientAddGroup.mk' principal) 0) = 0
    rw [map_zero, map_zero]
  refine ⟨base, sectionTwelveDivisorJoin23 a o D degree principal e delta points ?_⟩
  intro x
  rw [base, sub_zero]
  exact (based x).symm

#print axioms sectionTwelveAJJoin23
end Q484.Curve
