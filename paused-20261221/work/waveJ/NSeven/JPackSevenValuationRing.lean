import JPackSevenIntegerCompact
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L)

def n7_valuation_ring : ValuationSubring M where
  toSubring := n7_integer_ring M
  mem_or_inv_mem' b := by
    change b ∈ n7_integer_ring M ∨ b⁻¹ ∈ n7_integer_ring M
    rw [n7_integer_mem,n7_integer_mem]
    by_cases h : ‖(b : L)‖ ≤ 1
    · exact Or.inl h
    right
    change ‖(b : L)⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)

theorem n7_valuation_compact [FiniteDimensional ℚ_[p] M] :
    CompactSpace (n7_valuation_ring M) :=
  n7_integer_compact_space M

end
end Q484.PackSeven
