import Q484.HeightJointField

namespace Q484.AddChange

variable {K I : Type} [Field K] [NumberField K] [Finite I]

/-- All coordinates of the family descend along one inclusion over K. -/
theorem heightCoordinatesField (x : I → AlgebraicClosure K) :
    ∃ T : IntermediateField K (AlgebraicClosure K), NumberField T ∧
      ∃ y : I → T, ∀ i, T.val (y i) = x i := by
  let T := IntermediateField.adjoin K (Set.range x)
  letI : Finite (Set.range x) := (Set.finite_range x).to_subtype
  letI : FiniteDimensional K T :=
    IntermediateField.finiteDimensional_adjoin
      (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral)
  have mem : ∀ i, x i ∈ T := fun i =>
    IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
  exact ⟨T, NumberField.of_module_finite K T, fun i => ⟨x i, mem i⟩, fun _ => rfl⟩

/-- A normalized geometric tuple supplies the number field and homogeneous
representative needed by the pointwise height comparison. -/
theorem heightNormalizedCoordinatesField (x : I → AlgebraicClosure K)
    (b : I) (hb : x b = 1) :
    ∃ T : IntermediateField K (AlgebraicClosure K), NumberField T ∧
      ∃ y : I → T, y b ≠ 0 ∧ ∀ i, T.val (y i / y b) = x i := by
  obtain ⟨T, hT, y, hy⟩ := heightCoordinatesField x
  have h : y b = 1 := T.val.injective ((hy b).trans (hb.trans (map_one T.val).symm))
  refine ⟨T, hT, y, by rw [h]; exact one_ne_zero, ?_⟩
  intro i
  rw [h, div_one, hy]

end Q484.AddChange
