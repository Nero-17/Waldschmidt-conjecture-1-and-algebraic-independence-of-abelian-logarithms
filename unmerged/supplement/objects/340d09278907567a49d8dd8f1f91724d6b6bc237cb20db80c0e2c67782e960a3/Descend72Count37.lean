import Q484.CrystalFull.Descend72CardUpper34

namespace Q484.Crystal

theorem descend72Count37 (F : Type) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] : Countable F := by
  classical
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun f : Polynomial ℚ =>
    (f.aroots F).toFinset.finite_toSet.countable)).mono ?_
  intro x _
  have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  refine Set.mem_iUnion.mpr ⟨minpoly ℚ x, ?_⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_aroots (minpoly.ne_zero hx)).mpr
    (minpoly.aeval ℚ x))

#print axioms descend72Count37
end Q484.Crystal
