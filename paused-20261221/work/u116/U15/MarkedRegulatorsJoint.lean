import Q484.Signed.MarkedField
import Q484.Signed.Recovery

namespace Q484.Signed

/- §8, lines 3696–3706. K here is the field of marked periods. -/
theorem marked_regulators_joint {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b t A B x y : L}
    (ha : a ∈ (⊥ : IntermediateField K L)) (hb : b ∈ (⊥ : IntermediateField K L))
    (ht : t ∈ (⊥ : IntermediateField K L)) (hx : x ∈ (⊥ : IntermediateField K L))
    (hy : y ∈ (⊥ : IntermediateField K L)) (ht0 : t ≠ 0) (hb0 : b ≠ 0)
    (hxy : x ≠ y)
    (hi : AlgebraicIndependent K (fun i : Bool => if i then B else A)) :
    IntermediateField.adjoin K {regulatorValue a b t A B x, regulatorValue a b t A B y} = IntermediateField.adjoin K {A, B} ∧
    AlgebraicIndependent K (fun i : Bool =>
      if i then regulatorValue a b t A B y else regulatorValue a b t A B x) := by
  have hB : B ≠ 0 := by
    have h : Transcendental K B := hi.transcendental true
    intro hzero
    rw [hzero] at h
    exact h (isAlgebraic_zero (R := K))
  exact ⟨signed_field_eq ha hb ht hx hy ht0 hb0 hB hxy,
    regulators_over_marks ha hb ht hx hy ht0 hb0 hB hxy hi⟩
end Q484.Signed
